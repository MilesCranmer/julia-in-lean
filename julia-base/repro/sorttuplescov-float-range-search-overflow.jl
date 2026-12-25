# searchsorted* on a float range computes (x - first(a)) / step(a), which overflows
# to Inf for ranges spanning more than floatmax, and round(Integer, Inf) throws.
r = range(-1e308, 1e308, length=3)   # [-1.0e308, 0.0, 1.0e308]
x = 9e307
want = searchsortedlast(collect(r), x)    # 2
got = try
    searchsortedlast(r, x)
catch e
    e
end
println(want, " ", got isa Exception ? typeof(got) : got)
if got != want
    println("REPRODUCED sorttuplescov-float-range-search-overflow")
end

let r = LinRange(-1.0e308, 1.0e308, 3), x = 9.0e307
    @assert collect(r) == [-1.0e308, 0.0, 1.0e308]
    @assert all(isfinite, r) && isfinite(x)
    @assert isinf(step(r)) && isinf(x - first(r))
    @assert isnan((x - first(r)) / step(r) + 1)
    for f in (searchsortedfirst, searchsortedlast, searchsorted)
        want = f(collect(r), x)
        got = try
            f(r, x)
        catch e
            e
        end
        println("LinRange ", f, " expected ", want, " got ", got isa Exception ? typeof(got) : got)
        @assert got isa InexactError
    end
    println("REPRODUCED exact-LinRange-all-searchsorted")
end

let r = LinRange(Float16(-32), Float16(32), 765),
    x = prevfloat(Float16(32))
    capture(f) = try
        f()
    catch e
        e
    end
    shown(x) = x isa Exception ? string(nameof(typeof(x))) : repr(x)

    estimate = round(Integer, (x - first(r)) / step(r) + 1)
    want_first = searchsortedfirst(collect(r), x)
    want_last = searchsortedlast(collect(r), x)
    want_range = searchsorted(collect(r), x)
    got_first = capture(() -> searchsortedfirst(r, x))
    got_last = capture(() -> searchsortedlast(r, x))
    got_range = capture(() -> searchsorted(r, x))
    last_is_member = last(r) in r

    println("Float16 LinRange estimate = ", estimate, ", length = ", length(r))
    println("searchsortedfirst expected ", want_first, " got ", shown(got_first))
    println("searchsortedlast expected ", want_last, " got ", shown(got_last))
    println("searchsorted expected ", want_range, " got ", shown(got_range))
    println("last(r) in r expected true got ", last_is_member)

    reproduced = estimate > length(r) &&
                 got_first != want_first &&
                 got_last != want_last &&
                 got_range != want_range
    reproduced && println("REPRODUCED float16-LinRange-search-estimate-out-of-bounds")
end

let r = Base.StepRangeLen{Float16}(64.03125f0, 0.02f0, 2),
    x = last(r)
    result = try
        searchsortedfirst(r, x)
    catch e
        e
    end
    vector_answer = searchsortedfirst(collect(r), x)
    println("Float16 StepRangeLen searchsortedfirst expected ", vector_answer,
            " got ", result isa Exception ? string(nameof(typeof(result))) : repr(result))
    vector_answer == 2 && result isa BoundsError &&
        println("REPRODUCED float16-StepRangeLen-search-estimate-out-of-bounds")
end
