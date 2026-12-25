# Pinned source: base/broadcast.jl at f755f49a9e41380d7da126b3c1db9fe7f83dd027.
# Base only. Compare the specialized range broadcast with scalar arithmetic.
function check_counterexample()
    r = LinRange{Float16}(0.0, 0.1, 5)
    c = Float16(0.1)
    x, y = (r .* c)[4], r[4] * c
    println("Julia ", VERSION, ": specialized = ", repr(x), ", scalar = ", repr(y))
    println("bits = 0x", string(reinterpret(UInt16, x), base=16),
            ", 0x", string(reinterpret(UInt16, y), base=16))
    return reinterpret(UInt16, x) == 0x1fad &&
           reinterpret(UInt16, y) == 0x1fac && x != y
end
matched = try
    check_counterexample()
catch err
    println("observation: ", sprint(showerror, err))
    false
end
println((matched ? "REPRODUCED " : "NOT_REPRODUCED ") * "gaps-lin-mul-f16")
