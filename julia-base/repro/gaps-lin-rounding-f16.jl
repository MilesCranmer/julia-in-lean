# Pinned model: Julia f755f49a9e41380d7da126b3c1db9fe7f83dd027.
# Base only; this checks the exact counterexample, including output bit patterns.
# Stronger diagnostic candidate: LinRange docs do not promise correct rounding.
function check_counterexample()
    r = LinRange{Float16}(1.0, -0.3, 4)
    q = ((2) * Rational{BigInt}(first(r)) + (1) * Rational{BigInt}(last(r))) / (3)
    x = r[2]
    y = setprecision(BigFloat, 256) do
        Float16(BigFloat(numerator(q)) / BigFloat(denominator(q)))
    end
    println("exact binary-endpoint affine value = ", q)
    println("Julia ", VERSION, ": x = ", repr(x), ", y = ", repr(y))
    println("bits = 0x", string(reinterpret(UInt16, x), base=16),
            ", 0x", string(reinterpret(UInt16, y), base=16))
    return reinterpret(UInt16, x) == 0x3889 &&
           reinterpret(UInt16, y) == 0x3888 && x != y
end
matched = try
    check_counterexample()
catch err
    println("observation: ", sprint(showerror, err))
    false
end
println((matched ? "REPRODUCED " : "NOT_REPRODUCED ") * "gaps-lin-rounding-f16")
