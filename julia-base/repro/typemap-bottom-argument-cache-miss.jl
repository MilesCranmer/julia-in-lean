# A `Union{}` argument misses the cache entry that covers it, so every call takes the slow path.
f(@nospecialize(x::Type{<:Vector}), y) = 1
const ys = Any[1, 2.0, "a", :a, 0x1, Int8(1), Int16(1), Int32(1), nothing, 'c', 1f0]
function run(x, n)
    s = 0
    for _ in 1:n
        s += Base.inferencebarrier(f)(Base.inferencebarrier(x), Base.inferencebarrier(1))::Int
    end
    return s
end
for x in (Vector{Int}, Union{}), y in ys
    Base.inferencebarrier(f)(x, y)
end
time(x) = (run(x, 10); minimum(@elapsed(run(x, 10^5)) for _ in 1:10) * 1e4)
hit, miss = time(Vector{Int}), time(Union{})
println("Vector{Int}: ", round(Int, hit), " ns per call")
println("Union{}:     ", round(Int, miss), " ns per call")
miss > 3hit && println("REPRODUCED typemap-bottom-argument-cache-miss")
