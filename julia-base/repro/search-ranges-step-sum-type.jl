# The sum docstring in base/reduce.jl promises UInt for unsigned element types
# narrower than the machine word. Checks 1:3 ranges and ranges holding only zero.
println("Julia ", VERSION, " commit ", Base.GIT_VERSION_INFO.commit)
matched = true
for T in (UInt8, UInt16, UInt32)
    cases = (("UnitRange 1:3", T(1):T(3), 6),
             ("StepRange 1:1:3", T(1):T(1):T(3), 6),
             ("OneTo(3)", Base.OneTo(T(3)), 6),
             ("UnitRange 0:0", T(0):T(0), 0),
             ("StepRange 0:1:0", T(0):T(1):T(0), 0),
             ("OneTo(0)", Base.OneTo(T(0)), 0))
    for (kind, r, value) in cases
        observed = try sum(r) catch e; e end
        collected = try sum(collect(r)) catch e; e end
        ok = observed === Int64(value) && collected === UInt64(value) && eltype(r) === T
        global matched &= ok
        println(T, " ", kind, " value=", repr(observed),
                " range_sum_type=", typeof(observed),
                " collected_sum_type=", typeof(collected), " matches_model=", ok)
    end
end
println(matched ? "REPRODUCED search-ranges-step-sum-type" :
                  "NOT_REPRODUCED search-ranges-step-sum-type")
