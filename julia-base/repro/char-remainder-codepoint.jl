tryval(f) = try
    f()
catch err
    err
end
c = reinterpret(Char, 0x41c00000)
m = Base.ismalformed(c)
r = tryval(() -> c % UInt8)
println("ismalformed=", m, " c % UInt8=", repr(r))
if m && r isa Integer
    println("REPRODUCED char-remainder-codepoint")
end
