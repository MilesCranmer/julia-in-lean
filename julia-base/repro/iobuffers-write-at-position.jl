io = IOBuffer(view(zeros(UInt8, 4), 1:4); write=true, maxsize=8)
r = try write(io, "hello") catch e; e end
r isa MethodError && println("REPRODUCED iobuffers-write-at-position")
