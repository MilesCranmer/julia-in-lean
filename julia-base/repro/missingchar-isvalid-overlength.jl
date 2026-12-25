f(g) = try repr(g()) catch e; "THROWS " * first(split(sprint(showerror, e), '\n')) end

struct PackedASCII <: AbstractString
    c::Char
end
Base.lastindex(::PackedASCII) = 1
Base.iterate(s::PackedASCII, i::Int=1) = i == 1 ? (s.c, 5) : nothing

for u in (0xe9a9a5bf, 0xc2808080, 0x00800000, 0x41800000)
    c = reinterpret(Char, u)
    println(repr(u), ": ismalformed = ", Base.ismalformed(c), ", isoverlong = ", Base.isoverlong(c),
            ", isvalid = ", isvalid(c), ", codepoint = ", f(() -> codepoint(c)),
            ", Char(codepoint(c)) == c: ", f(() -> Char(codepoint(c)) == c))
end
println("isvalid(String(UInt8[0xe9, 0xa9, 0xa5, 0xbf])) = ", isvalid(String(UInt8[0xe9, 0xa9, 0xa5, 0xbf])))

c = reinterpret(Char, UInt32(0x41808080))
escaped_string = escape_string(String([c]), (); ascii=true, fullhex=true)
escaped_packed = escape_string(PackedASCII(c), (); ascii=true, fullhex=true)
println("isascii(c): ", isascii(c))
println("isvalid(c): ", isvalid(c))
println("Base.isoverlong(c): ", Base.isoverlong(c))
println("Base.ismalformed(c): ", Base.ismalformed(c))
println("ncodeunits(c): ", ncodeunits(c))
println("UInt32(c): ", repr(UInt32(c)))
println("escape_string(String([c]), (); ascii=true, fullhex=true): ", repr(escaped_string))
println("escape_string(PackedASCII(c), (); ascii=true, fullhex=true): ", repr(escaped_packed))
println("escape_string(\"A\"; ascii=true, fullhex=true): ",
        repr(escape_string("A", (); ascii=true, fullhex=true)))
packed_nul = reinterpret(Char, UInt32(0x00808080))
packed_nul_output = escape_string(PackedASCII(packed_nul), (); ascii=true, fullhex=true)
println("escape_string(PackedASCII(0x00808080), (); ascii=true, fullhex=true): ",
        repr(packed_nul_output), " (expected ", repr("\\u0000"), ")")

wide = reinterpret(Char, 0xe9a9a5bf)
nul_extra = reinterpret(Char, 0x00800000)
if isvalid(wide) && codepoint(wide) > 0x10ffff &&
        isvalid(nul_extra) && nul_extra != '\0' && codepoint(nul_extra) == 0 &&
        !isascii(c) && isvalid(c) && !Base.isoverlong(c) && !Base.ismalformed(c) &&
        ncodeunits(c) == 4 && UInt32(c) == 0x41 && c != 'A' &&
        escaped_string == "A\\x80\\x80\\x80" && escaped_packed == "\\x41" &&
        !isascii(packed_nul) && isvalid(packed_nul) &&
        !Base.isoverlong(packed_nul) && !Base.ismalformed(packed_nul) &&
        UInt32(packed_nul) == 0 && packed_nul_output == "\\x00"
    println("REPRODUCED missingchar-isvalid-overlength")
end
