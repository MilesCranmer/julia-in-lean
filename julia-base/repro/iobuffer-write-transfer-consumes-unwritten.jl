src = IOBuffer("abcd")
dst = IOBuffer(maxsize=2)
written = write(dst, src)
payload = String(take!(dst))
remainder = String(read(src))
println("bounded write returned = ", written)
println("destination = ", repr(payload))
println("source remainder = ", repr(remainder))

control_src = IOBuffer("abcd")
control_dst = IOBuffer(maxsize=4)
control_written = write(control_dst, control_src)
control = (control_written, String(take!(control_dst)), String(read(control_src)))
println("full-capacity control = ", repr(control))

if written == 2 && payload == "ab" && remainder == "" && control == (4, "abcd", "")
    println("REPRODUCED iobuffer-write-transfer-consumes-unwritten")
end
