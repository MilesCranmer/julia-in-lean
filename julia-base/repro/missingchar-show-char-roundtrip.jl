c = Char(0x110000)
s = repr(c)
println("c = Char(0x110000): ismalformed = ", Base.ismalformed(c), ", codepoint = ", repr(codepoint(c)))
println("repr(c) = ", s)
r = try repr(eval(Meta.parse(s))) catch e; "THROWS " * first(split(sprint(showerror, e), '\n')) end
println("eval(Meta.parse(repr(c))) = ", r)
println("Meta.parse(\"'\\\\xf4\\\\x90\\\\x80\\\\x80'\") == c: ", eval(Meta.parse("'\\xf4\\x90\\x80\\x80'")) == c)
startswith(r, "THROWS") && println("REPRODUCED missingchar-show-char-roundtrip")
# A non-malformed Char storing 'A' and a stray continuation byte: repr does not read back.
c2 = reinterpret(Char, 0x41800000)
s2 = repr(c2)
r2 = try eval(Meta.parse(s2)) catch e; e end
println("ismalformed(c2) = ", Base.ismalformed(c2), ", repr(c2) bytes = ", repr(collect(codeunits(s2))), ", read back = ", r2 isa Exception ? "THROWS" : repr(r2))
(r2 isa Exception || r2 != c2) && println("REPRODUCED missingchar-show-char-roundtrip")
