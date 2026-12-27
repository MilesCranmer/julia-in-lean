# Eight methods with a trailing `args...` make the method table nest 254 levels. Each level only
# steps to the next argument, so every uncached lookup walks all of them.
depth(m::Core.TypeMapLevel) = 1 + depth(m.any)
depth(m) = 0
chain(m) = 0
chain(a::Memory{Any}) = maximum((chain(a[i]) for i in eachindex(a) if isassigned(a, i)); init=0)
function chain(m::Core.TypeMapLevel)
    d = max(depth(m), chain(m.any))
    for a in (m.arg1, m.targ, m.name1, m.tname)
        d = max(d, chain(a))
    end
    return d
end
table() = isdefined(Core, :methodtable) ? Core.methodtable.defs : Core.GlobalMethods.defs
lookup() = Base._methods_by_ftype(Tuple{typeof(f), Vector{Bool}, Int}, -1, Base.get_world_counter())
f(x::Vector{Any}) = 0
before = chain(table())
depths = Int[]
for (k, T) in enumerate((Int, Int8, Int16, Int32, Float64, Float32, String, Symbol, UInt8, UInt16))
    @eval f(x::AbstractVector{$T}, args...) = $k
    Base.invokelatest(lookup)
    ns = minimum(@elapsed(Base.invokelatest(lookup)) for _ in 1:2000) * 1e9
    push!(depths, chain(table()))
    println(k + 1, " methods: ", depths[end], " levels, ", round(Int, ns), " ns per lookup")
end
before < 100 && depths[end] >= 250 && println("REPRODUCED typemap-vararg-level-chain")
