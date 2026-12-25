# Rechecks supplied UnitStepIntersectComplete and UnitStepIntersectSound.
# First paired-grid representatives for every BitInteger type, plus a signed
# empty-input soundness case. All checks are constant-space; huge ranges are
# never collected. Source: base/range.jl:1215-1228 at pinned f755f49a9e41380d7da126b3c1db9fe7f83dd027.
println("Julia ", VERSION, " commit ", Base.GIT_VERSION_INFO.commit)
matched = true
for T in (Int8, Int16, Int32, Int64, Int128)
    u = typemin(T):typemax(T)
    # Int8's exhaustive grid reaches max-5 first; the wider grid has max-2.
    b = typemax(T) - T(T === Int8 ? 5 : 2)
    r = typemin(T):T(10):b
    oracle_last = T(BigInt(typemin(T)) +
        10 * ((BigInt(b) - BigInt(typemin(T))) ÷ 10))
    predicted_stop = oracle_last - T(10)
    observed = try intersect(u, r) catch e; e end
    ok = observed isa StepRange && first(observed) == typemin(T) &&
        step(observed) == T(10) && last(observed) == predicted_stop &&
        last(r) == oracle_last && oracle_last in u && oracle_last in r &&
        !(oracle_last in observed)
    global matched &= ok
    println(T, " completeness input=(", typemin(T), ",10,", b,
            ") original_last=", oracle_last, " observed=", repr(observed),
            " matches_model=", ok)

    empty_step = (typemin(T) + one(T)):one(T):typemin(T)
    empty_observed = try intersect(u, empty_step) catch e; e end
    empty_ok = empty_observed isa StepRange && isempty(empty_step) &&
        !isempty(empty_observed) && first(empty_observed) == typemin(T) &&
        step(empty_observed) == one(T) && last(empty_observed) == typemax(T)
    global matched &= empty_ok
    println(T, " signed_empty_soundness input=", empty_step,
            " observed=", repr(empty_observed), " matches_model=", empty_ok)

    # First step/stop-pair failure: {0,typemin(T)} loses zero.
    pair_range = zero(T):typemin(T):typemin(T)
    pair_observed = try intersect(u, pair_range) catch e; e end
    pair_ok = pair_observed isa StepRange && length(pair_range) == 2 &&
        first(pair_observed) == typemin(T) && step(pair_observed) == typemin(T) &&
        last(pair_observed) == typemin(T) && length(pair_observed) == 1 &&
        zero(T) in pair_range && !(zero(T) in pair_observed)
    global matched &= pair_ok
    println(T, " step_stop_pairs input=(0,", typemin(T), ",", typemin(T),
            ") observed=", repr(pair_observed), " matches_model=", pair_ok)
end
for T in (UInt8, UInt16, UInt32, UInt64, UInt128)
    u = zero(T):typemax(T)
    empty_step = one(T):one(T):zero(T)
    observed = try intersect(u, empty_step) catch e; e end
    ok = observed isa StepRange && isempty(empty_step) && !isempty(observed) &&
        first(observed) == zero(T) && step(observed) == one(T) &&
        last(observed) == typemax(T)
    global matched &= ok
    println(T, " first_grid_empty input=(1,1,0) observed=", repr(observed),
            " matches_model=", ok)
    pair_range = typemax(T):one(T):zero(T)
    pair_observed = try intersect(u, pair_range) catch e; e end
    pair_ok = pair_observed isa StepRange && isempty(pair_range) &&
        !isempty(pair_observed) && first(pair_observed) == zero(T) &&
        step(pair_observed) == one(T) && last(pair_observed) == typemax(T)
    global matched &= pair_ok
    println(T, " step_stop_pairs_empty input=(", typemax(T),
            ",1,0) observed=", repr(pair_observed), " matches_model=", pair_ok)
end
println(matched ? "REPRODUCED search-ranges-step-intersect" :
                  "NOT_REPRODUCED search-ranges-step-intersect")
