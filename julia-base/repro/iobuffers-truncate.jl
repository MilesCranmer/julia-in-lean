io = IOBuffer(view(zeros(UInt8, 4), 1:4); write=true, maxsize=8)
r = try truncate(io, 5); nothing catch e; e end
r isa MethodError && println("REPRODUCED iobuffers-truncate")
