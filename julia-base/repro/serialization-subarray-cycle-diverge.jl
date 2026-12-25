using Serialization

# Bounded IO stream that aborts cleanly if serialize emits unbounded bytes
mutable struct BoundedIO <: IO
    written::Int
    limit::Int
end
function Base.write(io::BoundedIO, x::UInt8)
    io.written += 1
    io.written > io.limit && error("serialization diverged past $(io.limit) bytes")
    return 1
end
function Base.unsafe_write(io::BoundedIO, p::Ptr{UInt8}, n::UInt)
    io.written += Int(n)
    io.written > io.limit && error("serialization diverged past $(io.limit) bytes")
    return Int(n)
end

# Control: plain cyclic Vector{Any} terminates in 14 bytes via cycle_table
a_plain = Vector{Any}(undef, 1)
a_plain[1] = a_plain
ctrl_io = BoundedIO(0, 10_000)
serialize(ctrl_io, a_plain)
println("Plain cyclic Vector{Any} serialized bytes = ", ctrl_io.written)

# Bug: cyclic object graph through a SubArray (view) over Vector{Any}
a = Vector{Any}(undef, 2)
v = view(a, 1:1)
a[1] = v
a[2] = 42

sub_err = try
    bio = BoundedIO(0, 10_000)
    serialize(bio, a)
    nothing
catch e
    e
end
println("Cyclic SubArray via serialize(io, a) => ", typeof(sub_err), ": ", sub_err)

sub_direct_err = try
    bio2 = BoundedIO(0, 10_000)
    serialize(bio2, v)
    nothing
catch e
    e
end
println("Cyclic SubArray via serialize(io, v) => ", typeof(sub_direct_err), ": ", sub_direct_err)

if ctrl_io.written < 100 &&
   sub_err isa ErrorException && occursin("diverged", sub_err.msg) &&
   sub_direct_err isa ErrorException && occursin("diverged", sub_direct_err.msg)
    println("REPRODUCED serialization-subarray-cycle-diverge")
end
