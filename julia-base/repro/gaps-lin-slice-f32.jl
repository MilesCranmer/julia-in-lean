# Pinned model: Julia f755f49a9e41380d7da126b3c1db9fe7f83dd027.
# Base only; this checks the exact counterexample, including output bit patterns.
function check_counterexample()
    r = LinRange{Float32}(0.0, 0.1, 6)
    x, y = r[1:4][2], r[2]
    println("Julia ", VERSION, ": x = ", repr(x), ", y = ", repr(y))
    println("bits = 0x", string(reinterpret(UInt32, x), base=16),
            ", 0x", string(reinterpret(UInt32, y), base=16))
    return reinterpret(UInt32, x) == 0x3ca3d70b &&
           reinterpret(UInt32, y) == 0x3ca3d70a && x != y
end
matched = try
    check_counterexample()
catch err
    println("observation: ", sprint(showerror, err))
    false
end
println((matched ? "REPRODUCED " : "NOT_REPRODUCED ") * "gaps-lin-slice-f32")
