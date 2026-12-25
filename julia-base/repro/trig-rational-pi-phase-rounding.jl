# sinpi(2k + 1/2) = 1 and cospi(2k + 1) = -1 for integer k.
p = Int64(1) << 53
for (f, x, small, expected, rounded, wrong) in (
    (sinpi, (p + 1)//Int64(2), Int64(1)//Int64(2), 1.0, Float64(p ÷ 2), 0.0),
    (cospi, (p + 1)//Int64(1), Int64(1)//Int64(1), -1.0, Float64(p), 1.0),
)
    got = f(x)
    xf = float(x)
    control = f(small)
    println("$f($x) = ", got, "; expected = ", expected, "; float($x) = ", xf)
    println("$f($small) = ", control, "; expected = ", expected)
    @assert got === wrong && xf === rounded && f(xf) === got
    @assert control === expected
end
println("REPRODUCED trig-rational-pi-phase-rounding")
