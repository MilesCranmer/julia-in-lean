io = IOBuffer(maxsize=3, sizehint=3)
write(io, "abc")
v = take!(io)
a = reshape(v, 1, :)
s = String(v)
before = collect(codeunits(s))
a[1] = 0x41
after = collect(codeunits(s))
println("before = ", repr(String(copy(before))))
println("after = ", repr(String(copy(after))))
@assert before == UInt8[0x61, 0x62, 0x63]
@assert after == UInt8[0x41, 0x62, 0x63]
println("REPRODUCED transcode-string-vector-alias")
