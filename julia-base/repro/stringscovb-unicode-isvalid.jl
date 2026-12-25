c = reinterpret(Char, 0xe9a9a5bf)
u = codepoint(c)
println("isvalid(c) = ", isvalid(c), ", codepoint(c) = ", repr(u))
isvalid(c) && u > 0x10ffff && println("REPRODUCED stringscovb-unicode-isvalid")
