# Pinned source: f755f49a9e41380d7da126b3c1db9fe7f83dd027,
# base/twiceprecision.jl:647-713, base/range.jl:878,986-989.
# The Float16 fallback corrects its step in Float16; the subnormal step loses
# enough information that the final element differs from the supplied stop.
function check()
    a, b = Float16(0), Float16(1e-4)
    r = range(a, stop=b, length=4)
    return r isa StepRangeLen{Float16,Float64,Float64,Int64} &&
        reinterpret(UInt16, b) == 0x068e &&
        length(r) == 4 && first(r) == a &&
        reinterpret(UInt64, r.ref) == 0x0000000000000000 &&
        reinterpret(UInt64, r.step) == 0x3f01780000000000 &&
        r.offset == 1 && reinterpret(UInt16, last(r)) == 0x068d && last(r) != b
end
matched = try
    check()
catch
    false
end
println((matched ? "REPRODUCED " : "NOT_REPRODUCED ") * "gaps-low-endpoints-f16")
