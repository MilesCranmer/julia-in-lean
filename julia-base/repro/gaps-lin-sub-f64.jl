# Pinned source: base/broadcast.jl at f755f49a9e41380d7da126b3c1db9fe7f83dd027.
# Base only. Compare the specialized range broadcast with scalar arithmetic.
function check_counterexample()
    r = LinRange{Float64}(0.0, 0.1, 4)
    c = Float64(0.3)
    x, y = (r .- c)[3], r[3] - c
    println("Julia ", VERSION, ": specialized = ", repr(x), ", scalar = ", repr(y))
    println("bits = 0x", string(reinterpret(UInt64, x), base=16),
            ", 0x", string(reinterpret(UInt64, y), base=16))
    return reinterpret(UInt64, x) == 0xbfcddddddddddddd &&
           reinterpret(UInt64, y) == 0xbfcdddddddddddde && x != y
end
matched = try
    check_counterexample()
catch err
    println("observation: ", sprint(showerror, err))
    false
end
println((matched ? "REPRODUCED " : "NOT_REPRODUCED ") * "gaps-lin-sub-f64")
