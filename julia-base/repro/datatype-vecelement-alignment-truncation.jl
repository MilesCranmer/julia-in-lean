# jl_special_vector_alignment rounds a homogeneous VecElement tuple's byte size
# to a power of two. jl_datatype_layout_t stores that alignment in UInt16.

primitive type HugePrimitive 262144 end

struct NestedVector{T}
    lead::UInt8
    value::T
    tail::UInt8
end

# This is the storage pattern used by SIMD.jl's public Vec{N,T} type.
struct SIMDStyleVec{N,T}
    lanes::NTuple{N, Core.VecElement{T}}
end

vector_tuple(T, n) = NTuple{n, Core.VecElement{T}}

const BadTuple = NTuple{4097, Core.VecElement{Int64}}
const BadNested = NestedVector{BadTuple}

function tuple_value(value)
    Tuple(fill(Core.VecElement(Int64(value)), 4097))
end

Base.@noinline store_element!(values, value, index) = setindex!(values, value, index)
Base.@noinline first_lane(values, index) = values[index][1].value

function child(mode)
    if mode == "vector"
        a = tuple_value(1)
        b = tuple_value(2)
        values = Vector{BadTuple}(undef, 2)
        println("vector elsize = ", Base.elsize(values))
        store_element!(values, a, 1)
        store_element!(values, b, 2)
        println("vector pointers alias = ", pointer(values, 1) == pointer(values, 2))
        println("vector values = ", first_lane(values, 1), ", ", first_lane(values, 2))
    elseif mode == "memory"
        values = Memory{BadTuple}(undef, 2)
        println("memory elsize = ", Base.elsize(values))
        println("memory length = ", length(values))
    elseif mode == "ref"
        value = tuple_value(3)
        reference = Ref(value)
        GC.gc()
        println("ref value = ", reference[][1].value, ", ", reference[][end].value)
    elseif mode == "nested"
        value = tuple_value(4)
        wrapped = NestedVector(0x11, value, 0x22)
        GC.gc()
        println("nested fields = ", wrapped.lead, ", ", wrapped.value[1].value,
            ", ", wrapped.value[end].value, ", ", wrapped.tail)
    elseif mode == "reinterpret"
        bytes = zeros(UInt8, 2 * sizeof(BadTuple))
        values = reinterpret(BadTuple, bytes)
        println("reinterpret length = ", length(values), ", elsize = ", Base.elsize(values))
        println("reinterpret first = ", values[1][1].value)
    elseif mode == "copy"
        values = Vector{BadTuple}(undef, 2)
        copied = copy(values)
        println("copy lengths = ", length(values), ", ", length(copied),
            ", elsize = ", Base.elsize(copied))
    elseif mode == "map"
        value = tuple_value(5)
        mapped = map(x -> Core.VecElement(x.value + 1), value)
        println("map values = ", mapped[1].value, ", ", mapped[end].value)
    else
        error("unknown child mode: $mode")
    end
end

if length(ARGS) == 2 && ARGS[1] == "--child"
    child(ARGS[2])
    exit()
end

function main()
thresholds = ((Int8, 32769), (Int16, 16385), (Int32, 8193), (Int64, 4097),
    (Float32, 8193), (Float64, 4097))
threshold_ok = true
for (T, n) in thresholds
    below = vector_tuple(T, n - 1)
    first_bad = vector_tuple(T, n)
    below_alignment = Base.datatype_alignment(below)
    bad_alignment = Base.datatype_alignment(first_bad)
    println(T, ": n = ", n - 1, " alignment = ", below_alignment,
        "; n = ", n, " alignment = ", bad_alignment,
        ", sizeof = ", sizeof(first_bad))
    threshold_ok &= below_alignment == 32768 && bad_alignment == 0
end

huge_vector = NTuple{2, Core.VecElement{HugePrimitive}}
println("huge primitive vector: sizeof = ", sizeof(huge_vector),
    ", alignment = ", Base.datatype_alignment(huge_vector))

println("BadTuple: sizeof = ", sizeof(BadTuple),
    ", alignment = ", Base.datatype_alignment(BadTuple),
    ", aligned_sizeof = ", Base.aligned_sizeof(BadTuple),
    ", last_fieldoffset = ", fieldoffset(BadTuple, fieldcount(BadTuple)))
println("BadNested: sizeof = ", sizeof(BadNested),
    ", alignment = ", Base.datatype_alignment(BadNested),
    ", fieldoffsets = ", ntuple(i -> fieldoffset(BadNested, i), fieldcount(BadNested)))

for n in (4096, 4097)
    T = SIMDStyleVec{n, Int64}
    println("SIMD-style Vec{", n, ",Int64}: sizeof = ", sizeof(T),
        ", alignment = ", Base.datatype_alignment(T),
        ", fieldoffset = ", fieldoffset(T, 1))
end

nested_tuple = Tuple{UInt8, BadTuple, UInt8}
println("nested tuple: sizeof = ", sizeof(nested_tuple),
    ", alignment = ", Base.datatype_alignment(nested_tuple),
    ", fieldoffsets = ", ntuple(i -> fieldoffset(nested_tuple, i), fieldcount(nested_tuple)))

function run_child(mode)
    output = IOBuffer()
    command = `$(Base.julia_cmd()) --startup-file=no --history-file=no $(@__FILE__) --child $mode`
    process = run(pipeline(ignorestatus(command), stdout=output, stderr=output))
    text = String(take!(output))
    println("child ", mode, " exit = ", process.exitcode)
    isempty(text) || print(text)
    return process.exitcode, text
end

child_results = Dict(mode => run_child(mode) for mode in
    ("vector", "memory", "ref", "nested", "reinterpret", "copy", "map"))
downstream_failure = any(result -> result[1] != 0, values(child_results))
println("downstream child failure = ", downstream_failure)

if threshold_ok && Base.datatype_alignment(BadTuple) == 0 &&
        Base.aligned_sizeof(BadTuple) == 0
    println("REPRODUCED datatype-vecelement-alignment-truncation")
end
end

main()
