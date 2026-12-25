using SHA

struct OffsetBytes <: AbstractVector{UInt8}
    data::Vector{UInt8}
    first::Int
end
Base.size(x::OffsetBytes) = size(x.data)
Base.axes(x::OffsetBytes) = (x.first:(x.first + length(x.data) - 1),)
Base.IndexStyle(::Type{OffsetBytes}) = IndexLinear()
Base.getindex(x::OffsetBytes, i::Int) = x.data[i - x.first + 1]

function result(input)
    try
        return bytes2hex(sha256(input))
    catch err
        return string(nameof(typeof(err)), ": ", sprint(showerror, err))
    end
end

bytes = collect(codeunits("ordinary message"))
expected = bytes2hex(sha256(bytes))
zero_based = result(OffsetBytes(bytes, 0))
two_based = result(OffsetBytes(bytes, 2))
println("ordinary digest = ", expected)
println("zero-based digest = ", zero_based)
println("two-based digest = ", two_based)

if startswith(zero_based, "InexactError:") && two_based != expected
    println("REPRODUCED sha-offset-axis")
end
