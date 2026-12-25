# Reproducer for styledstrings-simplecolor-show-rpad
# StyledStrings.SimpleColor show / repr / MIME("text/plain") uses rpad(..., 2, '0')
# instead of lpad(..., 2, '0'), multiplying every RGB channel < 0x10 by 16.

using StyledStrings: SimpleColor

bad = true
for (r, g, b) in ((0x01, 0x02, 0x03), (0x00, 0x05, 0x0f), (0x0a, 0x0b, 0x0c))
    c = SimpleColor(r, g, b)
    rep = repr(c)
    plain = sprint(show, MIME("text/plain"), c)
    rt = eval(Meta.parse(rep))
    println("SimpleColor(", r, ", ", g, ", ", b, ") => repr=", rep,
            ", plain=", plain, ", roundtrip=", rt.value)
    global bad &= (rt != c && rt == SimpleColor(r < 0x10 ? r << 4 : r,
                                                g < 0x10 ? g << 4 : g,
                                                b < 0x10 ? b << 4 : b))
end

# Control: channels >= 0x10 already have 2 hex digits and round-trip cleanly
c_ok = SimpleColor(0x12, 0x34, 0x56)
rep_ok = repr(c_ok)
println("Control SimpleColor(0x12, 0x34, 0x56) => repr=", rep_ok,
        ", roundtrip_eq=", eval(Meta.parse(rep_ok)) == c_ok)
bad &= (eval(Meta.parse(rep_ok)) == c_ok)

bad && println("REPRODUCED styledstrings-simplecolor-show-rpad")
