# Pinned source: f755f49a9e41380d7da126b3c1db9fe7f83dd027,
# base/twiceprecision.jl:647-713, base/range.jl:878,986-989.
# Both endpoint and step are in the Float32 subnormal region. The successful
# public construction changes the endpoint by two Float32 representable steps.
function check()
    a, b = 0f0, 1f-38
    r = range(a, stop=b, length=5)
    return r isa StepRangeLen{Float32,Float64,Float64,Int64} &&
        reinterpret(UInt32, b) == 0x006ce3ee &&
        length(r) == 5 && first(r) == a &&
        reinterpret(UInt64, r.ref) == 0x0000000000000000 &&
        reinterpret(UInt64, r.step) == 0x37eb38fc00000000 &&
        r.offset == 1 && reinterpret(UInt32, last(r)) == 0x006ce3f0 && last(r) != b
end
matched = try
    check()
catch
    false
end
println((matched ? "REPRODUCED " : "NOT_REPRODUCED ") * "gaps-low-endpoints-f32")
