struct MaximumLengthBytes <: AbstractVector{UInt8} end
Base.size(::MaximumLengthBytes) = (typemax(Int),)
Base.IndexStyle(::Type{MaximumLengthBytes}) = IndexLinear()
function Base.getindex(v::MaximumLengthBytes, i::Int)
    checkbounds(v, i)
    return 0x61
end

if !isdefined(Base, :StringView)
    println("StringView is unavailable on Julia ", VERSION)
else
    sample = Base.StringView(MaximumLengthBytes())
    println("ncodeunits = ", ncodeunits(sample))
    println("first code unit = ", codeunit(sample, 1))
    result = try
        length(sample, 1, 1)
    catch error
        error
    end
    println("length(sample, 1, 1) result type = ", typeof(result))
    if ncodeunits(sample) == typemax(Int) && codeunit(sample, 1) == 0x61 && result isa BoundsError
        println("REPRODUCED strings-stringview-length-bound-overflow")
    end
end
