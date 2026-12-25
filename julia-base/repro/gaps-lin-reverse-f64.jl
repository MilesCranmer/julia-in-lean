# Pinned model: Julia f755f49a9e41380d7da126b3c1db9fe7f83dd027.
# Base only; this checks the exact counterexample, including output bit patterns.
function check_counterexample()
    r = LinRange{Float64}(0.0, 0.1, 4)
    x, y = reverse(r)[2], r[3]
    println("Julia ", VERSION, ": x = ", repr(x), ", y = ", repr(y))
    println("bits = 0x", string(reinterpret(UInt64, x), base=16),
            ", 0x", string(reinterpret(UInt64, y), base=16))
    return reinterpret(UInt64, x) == 0x3fb1111111111112 &&
           reinterpret(UInt64, y) == 0x3fb1111111111111 && x != y
end
matched = try
    check_counterexample()
catch err
    println("observation: ", sprint(showerror, err))
    false
end
println((matched ? "REPRODUCED " : "NOT_REPRODUCED ") * "gaps-lin-reverse-f64")
