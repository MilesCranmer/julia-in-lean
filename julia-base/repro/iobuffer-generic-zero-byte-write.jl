function probe(label, f)
    out = UInt8[0]
    io = IOBuffer(view(out, [1]); write=true)
    result = try
        repr(f(io))
    catch err
        string(typeof(err))
    end
    pos = position(io)
    println(label, " => ", result, "; out = ", out, "; position = ", pos)
    return result, out, pos
end

src = UInt8[41, 42]
direct = probe("unsafe_write(io, pointer(src), UInt(0))",
               io -> GC.@preserve src Base.unsafe_write(io, pointer(src), UInt(0)))
empty_vector = probe("write(io, UInt8[])", io -> write(io, UInt8[]))
empty_view = probe("write(io, view(src, 1:0))", io -> write(io, view(src, 1:0)))
empty_string = probe("write(io, \"\")", io -> write(io, ""))
empty_print = probe("print(io, \"\")", io -> print(io, ""))

control_io = IOBuffer(UInt8[0]; write=true)
control = write(control_io, src[1:0])
println("write(io, src[1:0]) on a Vector-backed buffer => ", control)

controlled = UInt8.(41:49)
out8 = zeros(UInt8, 8)
io8 = IOBuffer(view(out8, collect(1:8)); write=true)
long_result = try
    repr(write(io8, view(controlled, 1:0)))
catch err
    string(typeof(err))
end
long_pos = position(io8)
println("write(io, empty view with 9-byte parent) => ", long_result,
        "; out = ", out8, "; position = ", long_pos)

results = (direct, empty_vector, empty_view, empty_string, empty_print)
if all(result -> result[1] == "BoundsError" && result[3] == 0, results) &&
   direct[2] == UInt8[41] && empty_view[2] == UInt8[41] &&
   control == 0 && long_result == "BoundsError" &&
   out8 == controlled[1:8] && long_pos == 0
    println("REPRODUCED iobuffer-generic-zero-byte-write")
end
