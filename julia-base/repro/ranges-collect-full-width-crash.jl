r = typemin(Int):typemax(Int)
t = Iterators.take(r, 2)
filtered = collect(Iterators.filter(_ -> true, t))
take_collect = try
    collect(t)
catch error
    error
end
generator_unique = allunique(Base.Generator(_ -> 0, t))
mapped_unique = allunique(_ -> 0, t)
take_allequal = allequal(t)

capture(f) = try
    f()
catch error
    error
end
show_result(value) = value isa Exception ? sprint(showerror, value) : repr(value)

singleton = typemin(Int):typemin(Int)
cmp_range_singleton = capture(() -> cmp(r, singleton))
cmp_singleton_range = capture(() -> cmp(singleton, r))
isless_singleton_range = capture(() -> isless(singleton, r))
cmp_sanity = cmp(1:3, 1:1)

println("length(r) = ", length(r), ", isempty(r) = ", isempty(r))
println("length(t) = ", length(t))
println("collect(filter(_ -> true, t)) = ", repr(filtered))
println("collect(t) = ", repr(take_collect))
println("allunique(Base.Generator(_ -> 0, t)) = ", generator_unique)
println("allunique(_ -> 0, t) = ", mapped_unique)
println("allequal(t) = ", take_allequal)
println("cmp(r, singleton) = ", show_result(cmp_range_singleton))
println("cmp(singleton, r) = ", show_result(cmp_singleton_range))
println("isless(singleton, r) = ", show_result(isless_singleton_range))
println("cmp(1:3, 1:1) = ", cmp_sanity)

cmd = `$(Base.julia_cmd()) --startup-file=no -e 'collect(typemin(Int):typemax(Int)); println("collect returned")'`
p = run(pipeline(ignorestatus(cmd); stdout=devnull, stderr=devnull))
println("child exit code = ", p.exitcode, ", signal = ", p.termsignal)

take_failure = length(t) == 0 &&
    filtered == [typemin(Int), typemin(Int) + 1] &&
    take_collect isa ArgumentError &&
    generator_unique && mapped_unique && take_allequal
release_comparison_failure =
    cmp_range_singleton === -1 &&
    cmp_singleton_range === 1 &&
    isless_singleton_range === false
nightly_comparison_failure =
    cmp_range_singleton isa BoundsError &&
    cmp_singleton_range isa BoundsError &&
    isless_singleton_range isa BoundsError
comparison_failure =
    cmp_sanity == 1 && (release_comparison_failure || nightly_comparison_failure)
range_failure = length(r) == 0 && !isempty(r) &&
    (p.termsignal != 0 || p.exitcode != 0)

take_failure && comparison_failure && range_failure &&
    println("REPRODUCED ranges-collect-full-width-crash")
