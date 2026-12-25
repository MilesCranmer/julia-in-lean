using Base: AnnotatedString, AnnotatedIOBuffer, annotations

function test_overwrite(payload)
    io = AnnotatedIOBuffer()
    write(io, AnnotatedString("hello", [(1:5, :face, :red)]))
    seekstart(io)
    write(io, payload)
    read(seekstart(io), AnnotatedString)
end

res_str    = test_overwrite("world")
res_substr = test_overwrite(SubString("xxworldyy", 3, 7))
res_byte   = test_overwrite(UInt8('W'))
res_annot  = test_overwrite(AnnotatedString("world"))

println("overwrite with String          => ", repr(res_str))
println("overwrite with SubString       => ", repr(res_substr))
println("overwrite with UInt8('W')      => ", repr(res_byte))
println("overwrite with AnnotatedString => ", repr(res_annot))

if res_str == AnnotatedString("world", [(1:5, :face, :red)]) &&
   res_substr == AnnotatedString("world", [(1:5, :face, :red)]) &&
   res_byte == AnnotatedString("Wello", [(1:5, :face, :red)]) &&
   res_annot == AnnotatedString("world", [])
    println("REPRODUCED annotatediobuffer-plain-write-stale-annotations")
end
