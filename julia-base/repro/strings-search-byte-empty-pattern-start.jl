struct OffsetBytes <: AbstractVector{UInt8}
    data::Vector{UInt8}
    first::Int
end

Base.size(v::OffsetBytes) = (length(v.data),)
Base.axes(v::OffsetBytes) = (v.first:(v.first + length(v.data) - 1),)
Base.IndexStyle(::Type{OffsetBytes}) = IndexLinear()
Base.getindex(v::OffsetBytes, i::Int) = v.data[i - v.first + 1]

struct EdgeByte <: AbstractVector{UInt8}
    i::Int
end

Base.size(::EdgeByte) = (1,)
Base.axes(a::EdgeByte) = (Base.IdentityUnitRange(a.i:a.i),)
Base.IndexStyle(::Type{EdgeByte}) = IndexLinear()
Base.getindex(a::EdgeByte, i::Int) = i == a.i ? 0x41 : throw(BoundsError(a, i))

source = OffsetBytes(UInt8[], 0)
pattern = OffsetBytes(UInt8[], 1)
forward = findnext(pattern, source, 0)
reverse = findprev(pattern, source, 0)
edge = EdgeByte(typemax(Int))
wrapped_start = findnext(UInt8[], edge, typemin(Int))
valid_start = findnext(UInt8[], edge, typemax(Int))

println("findnext(empty, empty offset source, 0) = ", forward)
println("findprev(empty, empty offset source, 0) = ", reverse)
println("findnext(empty, EdgeByte(typemax), typemin) = ", wrapped_start)
println("findnext(empty, EdgeByte(typemax), typemax) = ", valid_start)

if forward == (1:0) && reverse == (-1:-2) && wrapped_start == (2:1) && valid_start == (1:0)
    println("REPRODUCED strings-search-byte-empty-pattern-start")
end
