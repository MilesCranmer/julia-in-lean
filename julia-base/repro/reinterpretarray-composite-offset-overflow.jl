struct Source3
    a::UInt8
    b::UInt8
    c::UInt8
end
struct Target3
    a::UInt8
    b::UInt8
    c::UInt8
end
mutable struct NearMinVector{T} <: AbstractVector{T}
    value::T
end
Base.size(::NearMinVector) = (1,)
Base.axes(::NearMinVector) = (typemin(Int) + 1:typemin(Int) + 1,)
Base.IndexStyle(::Type{<:NearMinVector}) = IndexLinear()
Base.getindex(a::NearMinVector, i::Int) =
    i == typemin(Int) + 1 ? a.value : throw(BoundsError(a, i))
Base.setindex!(a::NearMinVector, v, i::Int) =
    i == typemin(Int) + 1 ? (a.value = v; a) : throw(BoundsError(a, i))

parent = NearMinVector(Source3(0x01, 0x02, 0x03))
view = reinterpret(Target3, parent)
i = firstindex(view)
@assert i == typemin(Int) + 1
read = try view[i] catch err; err end
println("read: ", repr(read))
written = try view[i] = Target3(0x04, 0x05, 0x06); parent.value catch err; err end
println("write: ", repr(written))
(read isa Exception || written isa Exception) &&
    println("REPRODUCED reinterpretarray-composite-offset-overflow")
