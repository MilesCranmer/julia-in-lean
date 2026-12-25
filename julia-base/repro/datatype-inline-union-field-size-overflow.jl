module LayoutInlineUnionFieldSizeOverflow

primitive type P1 8 end

struct Duo{T}
    a::T
    b::T
end

struct LayoutHeader
    size::UInt32
    nfields::UInt32
    npointers::UInt32
    firstptr::Int32
    alignment::UInt16
    flags::UInt16
end

function define_candidate()
    Core.eval(@__MODULE__, :(const S0 = P1))
    for i in 1:30
        Core.eval(@__MODULE__, Meta.parse("const S$i = Duo{S$(i - 1)}"))
    end
    fields = join(("f$i::S$i" for i in 0:30), "\n")
    Core.eval(@__MODULE__, Meta.parse("struct BigPayload\n$fields\nend"))
    Core.eval(@__MODULE__, Meta.parse("struct Holder\nx::Union{P1,BigPayload}\nend"))
    BigPayload = Base.invokelatest(Core.getglobal, @__MODULE__, :BigPayload)
    Holder = Base.invokelatest(Core.getglobal, @__MODULE__, :Holder)
    return BigPayload, Holder
end

function inspect_candidate(BigPayload, Holder)
    layout_ptr = getfield(Holder, :layout)
    header = unsafe_load(Ptr{LayoutHeader}(layout_ptr))
    fielddesc_type = Int((header.flags >> 1) & 3)
    fields_ptr = layout_ptr + sizeof(LayoutHeader)
    raw_descriptor = fielddesc_type == 0 ? UInt32(unsafe_load(Ptr{UInt8}(fields_ptr))) :
        fielddesc_type == 1 ? UInt32(unsafe_load(Ptr{UInt16}(fields_ptr))) :
        unsafe_load(Ptr{UInt32}(fields_ptr))
    stored_size = raw_descriptor >> 1
    expected_payload = UInt64(2)^31 - 1
    expected_field_size = expected_payload + 1
    println("payload sizeof = ", sizeof(BigPayload))
    println("holder sizeof = ", sizeof(Holder))
    println("layout size = ", header.size)
    println("field descriptor type = ", fielddesc_type)
    println("stored field size = ", stored_size)
    println("expected field size = ", expected_field_size)
    if sizeof(BigPayload) == expected_payload && sizeof(Holder) == expected_field_size &&
            header.size == expected_field_size && stored_size != expected_field_size
        println("MISMATCH")
    end
end

function child()
    BigPayload, Holder = define_candidate()
    Base.invokelatest(inspect_candidate, BigPayload, Holder)
end

if ARGS == ["--child"]
    child()
    exit()
end

output = IOBuffer()
command = `$(Base.julia_cmd()) --startup-file=no --history-file=no $(@__FILE__) --child`
process = run(pipeline(ignorestatus(command), stdout=output, stderr=output))
text = String(take!(output))
println("child exit = ", process.exitcode)
print(text)
if process.exitcode == 0 && occursin("MISMATCH", text)
    println("REPRODUCED datatype-inline-union-field-size-overflow")
else
    println("NOT REPRODUCED datatype-inline-union-field-size-overflow")
end

end
