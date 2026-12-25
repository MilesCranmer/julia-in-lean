# General property: StepRangeSumFull, search-ranges-step-sum-overflow.
# Source: base/range.jl:1468-1473 at f755f49a9e41380d7da126b3c1db9fe7f83dd027.
# The mathematical oracle is computed with BigInt; no range is collected.
# Modular integer arithmetic is allowed by the expected result.  The modeled
# result differs from that residue when the cardinality wraps.
println("Julia ", VERSION, " commit ", Base.GIT_VERSION_INFO.commit)
function residue(x::BigInt, ::Type{T}) where T
    modulus = big(1) << (8 * sizeof(T))
    y = mod(x, modulus)
    if T <: Signed && y > typemax(T)
        y -= modulus
    end
    T(y)
end
matched = true
for T in (Int64, UInt64, Int128, UInt128)
    a, b = typemin(T), typemax(T)
    r = a:T(1):b
    n = BigInt(b) - BigInt(a) + 1
    exact_sum = n * (BigInt(a) + BigInt(b)) ÷ 2
    expected = residue(exact_sum, T)
    observed = try sum(r) catch e; e end
    ok = observed === T(0) && observed != expected
    global matched &= ok
    println(T, " full_span count=", n, " observed=", repr(observed),
            " correct_modular_sum=", expected, " matches_model=", ok)
    if T <: Signed
        for endpoint in (T(-1), T(0))
            prefix = a:T(1):endpoint
            np = BigInt(endpoint) - BigInt(a) + 1
            exact_prefix = np * (BigInt(a) + BigInt(endpoint)) ÷ 2
            expected_prefix = residue(exact_prefix, T)
            observed_prefix = try sum(prefix) catch e; e end
            predicted = T(1) << (8 * sizeof(T) - 2)
            okp = observed_prefix === predicted && observed_prefix != expected_prefix
            global matched &= okp
            println(T, " overflowing_prefix stop=", endpoint, " count=", np,
                    " observed=", repr(observed_prefix),
                    " correct_modular_sum=", expected_prefix, " matches_model=", okp)
        end
        # First unrestricted-sum failure in the step/stop pair sweep.
        descending = zero(T):-one(T):typemin(T)
        nd = 1 - BigInt(typemin(T))
        exact_descending = nd * BigInt(typemin(T)) ÷ 2
        expected_descending = residue(exact_descending, T)
        observed_descending = try sum(descending) catch e; e end
        predicted_descending = one(T) << (8 * sizeof(T) - 2)
        okd = observed_descending === predicted_descending &&
            observed_descending != expected_descending
        global matched &= okd
        println(T, " descending_prefix input=(0,-1,", typemin(T), ") count=", nd,
                " observed=", repr(observed_descending),
                " correct_modular_sum=", expected_descending, " matches_model=", okd)
    end
end
println(matched ? "REPRODUCED search-ranges-step-sum-overflow" :
                  "NOT_REPRODUCED search-ranges-step-sum-overflow")
