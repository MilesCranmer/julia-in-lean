const ID = "rooting-abstractarray-pointer-conversion"
const rescued_buffers = Vector{Vector{UInt8}}()
const conversion_finalized = Ref(false)

struct FreshPointerArray <: AbstractVector{UInt8}
    data::Vector{UInt8}
end
Base.size(a::FreshPointerArray) = size(a.data)
Base.getindex(a::FreshPointerArray, i::Int) = a.data[i]

mutable struct ConvertedPointerBuffer
    data::Vector{UInt8}
end

function Base.cconvert(::Type{Ptr{UInt8}}, a::FreshPointerArray)
    converted = ConvertedPointerBuffer(copy(a.data))
    finalizer(converted) do buffer
        fill!(buffer.data, 0xe7)
        push!(rescued_buffers, buffer.data)
        conversion_finalized[] = true
    end
    return converted
end

Base.unsafe_convert(::Type{Ptr{UInt8}}, converted::ConvertedPointerBuffer) =
    GC.@preserve converted pointer(converted.data)

@noinline function source_and_pointer()
    source = FreshPointerArray(fill(UInt8(0x2a), 256))
    pointer_value = GC.@preserve source pointer(source)
    return source, pointer_value
end

function run_case()
    empty!(rescued_buffers)
    conversion_finalized[] = false
    source, pointer_value = source_and_pointer()
    observed = UInt8(0)
    GC.@preserve source begin
        for round in 1:8
            junk = [fill(UInt8(i % 256), 256) for i in 1:20_000]
            GC.gc(true)
            empty!(junk)
            GC.gc(true)
            yield()
            conversion_finalized[] && break
        end
        observed = unsafe_load(pointer_value)
    end
    return conversion_finalized[] && observed == 0xe7
end

if "--gcthreads-child" in ARGS
    run_case() && println("GCTHREADS_REPRODUCED")
else
    normal = run_case()
    child = read(`$(Base.julia_cmd()) --startup-file=no --history-file=no --gcthreads=2 $(@__FILE__) --gcthreads-child`, String)
    if normal && occursin("GCTHREADS_REPRODUCED", child)
        println("REPRODUCED $ID")
    else
        println("NOT REPRODUCED $ID normal=$normal gcthreads=$(repr(child))")
    end
end
