# Pinned model: Julia f755f49a9e41380d7da126b3c1db9fe7f83dd027.
# Base only; this checks the exact counterexample, including output bit patterns.
# Stronger diagnostic candidate: LinRange docs do not promise correct rounding.
function check_counterexample()
    r = LinRange{Float32}(1.0, -0.1, 4)
    q = ((1) * Rational{BigInt}(first(r)) + (2) * Rational{BigInt}(last(r))) / (3)
    x = r[3]
    y = setprecision(BigFloat, 256) do
        Float32(BigFloat(numerator(q)) / BigFloat(denominator(q)))
    end
    println("exact binary-endpoint affine value = ", q)
    println("Julia ", VERSION, ": x = ", repr(x), ", y = ", repr(y))
    println("bits = 0x", string(reinterpret(UInt32, x), base=16),
            ", 0x", string(reinterpret(UInt32, y), base=16))
    return reinterpret(UInt32, x) == 0x3e888889 &&
           reinterpret(UInt32, y) == 0x3e888888 && x != y
end
matched = try
    check_counterexample()
catch err
    println("observation: ", sprint(showerror, err))
    false
end
println((matched ? "REPRODUCED " : "NOT_REPRODUCED ") * "gaps-lin-rounding-f32")
