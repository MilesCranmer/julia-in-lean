# Reproducer for weakdict-get-nothing-keyerror
# WeakKeyDict (and WeakValueIdDict on nightly) throw KeyError(nothing) from
# get(d, nothing, default) and get(f, d, nothing) instead of returning default,
# breaking `nothing in keys(d)` and `(nothing => v) in d`.

wkd = WeakKeyDict()
println("haskey(wkd, nothing) = ", haskey(wkd, nothing))
println("pop!(wkd, nothing, :d) = ", repr(pop!(wkd, nothing, :d)))
println("getkey(wkd, nothing, :d) = ", repr(getkey(wkd, nothing, :d)))

e1 = try get(wkd, nothing, :d) catch e; e end
e2 = try get(() -> :d, wkd, nothing) catch e; e end
e3 = try nothing in keys(wkd) catch e; e end
e4 = try (nothing => 1) in wkd catch e; e end

println("get(wkd, nothing, :d) => ", repr(e1))
println("get(() -> :d, wkd, nothing) => ", repr(e2))
println("nothing in keys(wkd) => ", repr(e3))
println("(nothing => 1) in wkd => ", repr(e4))

if isdefined(Base, :WeakValueIdDict)
    wvd = Base.WeakValueIdDict()
    ev1 = try get(wvd, nothing, :d) catch e; e end
    ev2 = try (nothing => 1) in wvd catch e; e end
    println("WeakValueIdDict get(wvd, nothing, :d) => ", repr(ev1))
    println("WeakValueIdDict (nothing => 1) in wvd => ", repr(ev2))
end

if !haskey(wkd, nothing) &&
   pop!(wkd, nothing, :d) === :d &&
   e1 isa KeyError && e2 isa KeyError && e3 isa KeyError && e4 isa KeyError
    println("REPRODUCED weakdict-get-nothing-keyerror")
end
