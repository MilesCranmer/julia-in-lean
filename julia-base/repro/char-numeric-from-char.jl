tryval(f) = try
    f()
catch err
    err
end
c = reinterpret(Char, 0x41c00000)
m = Base.ismalformed(c)
i32 = tryval(() -> Int32(c))
i64 = tryval(() -> Int(c))
println("ismalformed=", m, " Int32=", repr(i32), " Int=", repr(i64))
if m && i32 isa Integer && i64 isa Integer
    println("REPRODUCED char-numeric-from-char")
end
