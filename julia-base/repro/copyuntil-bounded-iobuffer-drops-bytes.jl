src = IOBuffer("ab\nc")
dst = IOBuffer(maxsize=1)
copy_result = try
    copyuntil(dst, src, 0x0a)
    nothing
catch err
    err
end
observed = (String(take!(dst)), String(read(src)))

dst2 = IOBuffer(maxsize=1)
written = write(dst2, "ab")

println("copyuntil(dst, src, 0x0a): ", repr(copy_result))
println("(take!(dst), read(src)): ", repr(observed))
println("write(dst2, \"ab\"): ", written)

if copy_result === nothing && observed == ("a", "c") && written == 1
    println("REPRODUCED copyuntil-bounded-iobuffer-drops-bytes")
end
