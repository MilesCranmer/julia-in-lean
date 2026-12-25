# Pinned model: Julia f755f49a9e41380d7da126b3c1db9fe7f83dd027.
# Base only; this checks the exact counterexample, including output bit patterns.
function check_counterexample()
    r = LinRange{Float64}(0.0, 0.1, 5)
    x, y = r[2:5][3], r[4]
    println("Julia ", VERSION, ": x = ", repr(x), ", y = ", repr(y))
    println("bits = 0x", string(reinterpret(UInt64, x), base=16),
            ", 0x", string(reinterpret(UInt64, y), base=16))
    return reinterpret(UInt64, x) == 0x3fb3333333333333 &&
           reinterpret(UInt64, y) == 0x3fb3333333333334 && x != y
end
matched = try
    check_counterexample()
catch err
    println("observation: ", sprint(showerror, err))
    false
end
println((matched ? "REPRODUCED " : "NOT_REPRODUCED ") * "gaps-lin-slice-f64")
