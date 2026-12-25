# IOBuffer over a view, written past its length, then seekstart and read
io = IOBuffer(view(zeros(UInt8, 4), 1:4); read=true, write=true, truncate=true)
bytes = UInt8[0x68, 0x65, 0x6c, 0x6c, 0x6f]
r = try
    write(io, bytes)
    seekstart(io)
    read(io)
catch e
    e
end
println("roundtrip result = ", r isa Exception ? typeof(r) : r)
(r isa MethodError || r != bytes) && println("REPRODUCED iobuffers-write-read-roundtrip")
