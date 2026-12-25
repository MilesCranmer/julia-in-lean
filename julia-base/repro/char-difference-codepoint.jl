tryval(f) = try
    f()
catch err
    err
end
c = reinterpret(Char, 0x41c00000)
m = Base.ismalformed(c)
d = tryval(() -> c - 'A')
println("ismalformed=", m, " c - 'A'=", repr(d))
if m && d isa Integer
    println("REPRODUCED char-difference-codepoint")
end
