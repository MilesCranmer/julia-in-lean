tryval(f) = try
    f()
catch err
    err
end
c = reinterpret(Char, 0x41800000)  # 'A' followed by a stray continuation byte 0x80
m = Base.ismalformed(c)
bytes = codeunits(string(c))
decoded = collect(String(copy(bytes)))
println("ismalformed=", m, " bytes=", repr(collect(bytes)), " decodes to ", length(decoded), " chars: ", repr(decoded))
if !m && length(decoded) != 1
    println("REPRODUCED char-ismalformed-exact-sequence")
end
