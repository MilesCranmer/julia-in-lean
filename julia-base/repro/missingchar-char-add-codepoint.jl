tryval(f) = try
    f()
catch err
    err
end
c = reinterpret(Char, 0x41c00000)
m = Base.ismalformed(c)
s = tryval(() -> c + 1)
println("ismalformed=", m, " c + 1=", repr(s))
if m && s isa Char
    println("REPRODUCED missingchar-char-add-codepoint")
end
