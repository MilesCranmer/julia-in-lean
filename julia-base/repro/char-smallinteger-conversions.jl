tryval(f) = try
    f()
catch err
    err
end
c = reinterpret(Char, 0x41c00000)
m = Base.ismalformed(c)
b = tryval(() -> UInt8(c))
println("ismalformed=", m, " UInt8(c)=", repr(b))
if m && b isa Integer
    println("REPRODUCED char-smallinteger-conversions")
end
