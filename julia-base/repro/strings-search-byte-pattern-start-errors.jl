struct OffsetBytes <: AbstractVector{UInt8}
    data::Vector{UInt8}
    first::Int
end
Base.size(v::OffsetBytes) = (length(v.data),)
Base.axes(v::OffsetBytes) = (v.first:(v.first + length(v.data) - 1),)
Base.IndexStyle(::Type{OffsetBytes}) = IndexLinear()
Base.getindex(v::OffsetBytes, i::Int) = v.data[i - v.first + 1]

haystack = OffsetBytes(UInt8[0x40, 0x52], typemax(Int) - 1)
pattern = UInt8[0x40, 0x52]
start = typemin(Int)
result = try
    findnext(pattern, haystack, start)
catch e
    e
end
println("findnext result = ", result)
if result === nothing
    println("REPRODUCED strings-search-byte-pattern-start-errors")
end
