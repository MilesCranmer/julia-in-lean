struct EdgeByte <: AbstractVector{UInt8}
    i::Int
end

Base.size(::EdgeByte) = (1,)
Base.axes(a::EdgeByte) = (Base.IdentityUnitRange(a.i:a.i),)
Base.IndexStyle(::Type{EdgeByte}) = IndexLinear()
Base.getindex(a::EdgeByte, i::Int) = i == a.i ? 0x41 : throw(BoundsError(a, i))

start = typemin(Int)
result = findnext(UInt8[0x41, 0x41], EdgeByte(start), start)
println("findnext([0x41, 0x41], EdgeByte(typemin(Int)), typemin(Int)) = ", result)

if result == (typemax(Int):(typemax(Int) - 1))
    println("REPRODUCED stringscova-search-offset-pattern-range")
end
