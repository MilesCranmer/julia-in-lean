io = PipeBuffer(view(zeros(UInt8, 4), 1:4); maxsize=8)
r = try write(io, "hello") catch e; e end
r isa MethodError && println("REPRODUCED iobuffers-append-at-end")
