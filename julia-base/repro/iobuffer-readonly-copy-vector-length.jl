data = UInt8[0x41, 0x42, 0x43]
@assert pop!(data) == 0x43
io = IOBuffer(data; read=true, write=false, maxsize=3)
copied = copy(io)
source_bytes = read(io)
copied_bytes = read(copied)
println("vector after pop!: ", data)
println("source bytes: ", source_bytes, "; copied bytes: ", copied_bytes)
@assert source_bytes == UInt8[0x41, 0x42]
@assert copied_bytes == UInt8[0x41, 0x42, 0x43]

seek(io, 1)
@assert mark(io) == 1
marked_copy = copy(io)
@assert position(marked_copy) == 1
@assert reset(marked_copy) == 1
@assert reset(io) == 1
@assert !ismarked(marked_copy) && !ismarked(io)
println("read after reset: source=", read(io), "; copy=", read(marked_copy))

normal = IOBuffer(UInt8[0x41, 0x42, 0x43]; read=true, write=true, maxsize=5)
seek(normal, 1)
@assert mark(normal) == 1
truncate(normal, 2)
@assert reset(normal) == 1
truncate(normal, 4)
seekstart(normal)
@assert read(normal) == UInt8[0x41, 0x42, 0x00, 0x00]
seek(normal, -1)
@assert position(normal) == 0
seek(normal, 99)
@assert position(normal) == 4
println("ordinary truncate/grow/mark/reset and seek clamping: expected values")

writable = IOBuffer(UInt8[0x41, 0x42]; read=true, write=true)
writable_copy = copy(writable)
@assert write(writable_copy, UInt8(0x5a)) == 1
@assert read(writable) == UInt8[0x41, 0x42]
seekstart(writable_copy)
@assert read(writable_copy) == UInt8[0x5a, 0x42]
println("writable copy storage independence: expected values")
println("REPRODUCED iobuffer-readonly-copy-vector-length")
