# Pinned source: f755f49a9e41380d7da126b3c1db9fe7f83dd027,
# base/twiceprecision.jl:647-668 -> 670-681 -> round(Int64, -Inf16).
# All inputs lie in the public constructor's ordinary finite, positive-length
# domain. The observed conversion failure occurs before reference selection.
function check()
    a, b, n = Float16(0.1), Float16(0.1001), 1000
    reinterpret(UInt16, a) == 0x2e66 || return false
    reinterpret(UInt16, b) == 0x2e68 || return false
    try
        range(a, stop=b, length=n)
        return false
    catch err
        return err isa InexactError && hasproperty(err, :func) &&
            hasproperty(err, :args) && err.func === :Int64 &&
            err.args == (Int64, Float16(-Inf))
    end
end
matched = try
    check()
catch
    false
end
println((matched ? "REPRODUCED " : "NOT_REPRODUCED ") * "gaps-low-construction-total-f16")
