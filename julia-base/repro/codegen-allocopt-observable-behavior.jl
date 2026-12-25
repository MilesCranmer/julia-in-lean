using InteractiveUtils

mutable struct ProbeVictim
    token::UInt
end

mutable struct ProbeCopyBox
    child::Any
    tag::UInt
end

const bug_id = "codegen-allocopt-observable-behavior"
const weakref_iterations = 50
const contents_iterations = 12
const pressure_sink = Ref{Any}(nothing)
const escape_sink = Ref{Any}(nothing)

@noinline function probe_clone_copy(source::Ptr{ProbeCopyBox}, destination::Ptr{ProbeCopyBox})
    clone = unsafe_load(source)
    GC.gc(true)
    unsafe_store!(destination, clone)
    return nothing
end

@noinline function probe_escaped_copy(source::Ptr{ProbeCopyBox}, destination::Ptr{ProbeCopyBox})
    clone = unsafe_load(source)
    escape_sink[] = clone
    GC.gc(true)
    unsafe_store!(destination, clone)
    escape_sink[] = nothing
    return nothing
end

@noinline function probe_weakref_once()
    bytes = sizeof(ProbeCopyBox)
    source_memory = Ptr{UInt8}(Libc.malloc(bytes))
    destination_memory = Ptr{UInt8}(Libc.malloc(bytes))
    token = rand(UInt)
    child = ProbeVictim(token)
    weak = WeakRef(child)

    unsafe_store!(Ptr{Any}(source_memory), child)
    unsafe_store!(Ptr{UInt}(source_memory + sizeof(Ptr{Cvoid})), token)
    clone = GC.@preserve child unsafe_load(Ptr{ProbeCopyBox}(source_memory))
    child = nothing

    for _ in 1:4
        GC.gc(true)
    end

    unsafe_store!(Ptr{ProbeCopyBox}(destination_memory), clone)
    collected = weak.value === nothing
    contents_ok = false
    if !collected
        recovered = unsafe_load(Ptr{Any}(destination_memory))
        contents_ok = recovered isa ProbeVictim &&
            recovered.token == token && clone.tag == token
    end

    Libc.free(source_memory)
    Libc.free(destination_memory)
    return collected, contents_ok
end

@noinline function probe_escaped_control_once()
    bytes = sizeof(ProbeCopyBox)
    source_memory = Ptr{UInt8}(Libc.malloc(bytes))
    destination_memory = Ptr{UInt8}(Libc.malloc(bytes))
    token = rand(UInt)
    child = ProbeVictim(token)
    weak = WeakRef(child)

    unsafe_store!(Ptr{Any}(source_memory), child)
    unsafe_store!(Ptr{UInt}(source_memory + sizeof(Ptr{Cvoid})), token)
    clone = GC.@preserve child unsafe_load(Ptr{ProbeCopyBox}(source_memory))
    escape_sink[] = clone
    child = nothing

    for _ in 1:4
        GC.gc(true)
    end

    unsafe_store!(Ptr{ProbeCopyBox}(destination_memory), clone)
    collected = weak.value === nothing
    contents_ok = false
    if !collected
        recovered = unsafe_load(Ptr{Any}(destination_memory))
        contents_ok = recovered isa ProbeVictim &&
            recovered.token == token && clone.tag == token
    end
    escape_sink[] = nothing

    Libc.free(source_memory)
    Libc.free(destination_memory)
    return collected, contents_ok
end

@noinline function probe_contents_once()
    bytes = sizeof(ProbeCopyBox)
    source_memory = Ptr{UInt8}(Libc.malloc(bytes))
    destination_memory = Ptr{UInt8}(Libc.malloc(bytes))
    token = rand(UInt)
    child = fill(token, 8)

    unsafe_store!(Ptr{Any}(source_memory), child)
    unsafe_store!(Ptr{UInt}(source_memory + sizeof(Ptr{Cvoid})), token)
    clone = GC.@preserve child unsafe_load(Ptr{ProbeCopyBox}(source_memory))
    child = nothing

    GC.gc(true)
    pressure = Vector{Vector{UInt}}(undef, 20_000)
    for i in eachindex(pressure)
        pressure[i] = fill(token ⊻ UInt(i), 8)
    end
    pressure_sink[] = pressure

    unsafe_store!(Ptr{ProbeCopyBox}(destination_memory), clone)
    recovered = unsafe_load(Ptr{Any}(destination_memory))
    contents_ok = recovered isa Vector{UInt} && length(recovered) == 8 &&
        all(==(token), recovered) && clone.tag == token
    pressure_sink[] = nothing

    Libc.free(source_memory)
    Libc.free(destination_memory)
    return contents_ok
end

function llvm_text(f, optimize)
    io = IOBuffer()
    code_llvm(io, f, Tuple{Ptr{ProbeCopyBox}, Ptr{ProbeCopyBox}};
        optimize, raw=true, dump_module=false)
    return String(take!(io))
end

println("sizeof(ProbeCopyBox)=", sizeof(ProbeCopyBox))
for (label, f) in (("movable", probe_clone_copy),
                   ("escaped", probe_escaped_copy))
    for optimize in (false, true)
        ir = llvm_text(f, optimize)
        println("IR variant=", label, " optimize=", optimize,
            " gc_alloc=", occursin("gc_alloc_obj", ir) ||
                         occursin("gc_small_alloc", ir),
            " memcpy=", occursin("llvm.memcpy", ir),
            " pointerref_box=", occursin("pointerref_box", ir),
            " byte_alloca=", occursin("alloca [2 x i64]", ir))
        for line in split(ir, '\n')
            if any(needle -> occursin(needle, line),
                ("gc_alloc_obj", "gc_small_alloc", "llvm.memcpy",
                 "pointerref_box", "gc_slot_addr", "alloca [2 x i64]"))
                println(line)
            end
        end
    end
end

weakref_failure = Ref{Any}(nothing)
for i in 1:weakref_iterations
    collected, contents_ok = probe_weakref_once()
    if collected || !contents_ok
        weakref_failure[] = (iteration=i, collected, contents_ok)
        break
    end
end

escaped_control_failure = Ref{Any}(nothing)
for i in 1:weakref_iterations
    collected, contents_ok = probe_escaped_control_once()
    if collected || !contents_ok
        escaped_control_failure[] = (iteration=i, collected, contents_ok)
        break
    end
end

contents_failure = Ref{Any}(nothing)
for i in 1:contents_iterations
    if !probe_contents_once()
        contents_failure[] = (iteration=i,)
        break
    end
end

println("weakref_variant=", something(weakref_failure[], "passed"))
println("escaped_control=", something(escaped_control_failure[], "passed"))
println("contents_variant=", something(contents_failure[], "passed"))
if weakref_failure[] !== nothing &&
   escaped_control_failure[] === nothing &&
   contents_failure[] !== nothing
    println("REPRODUCED ", bug_id)
else
    println("NOT_REPRODUCED ", bug_id)
end
