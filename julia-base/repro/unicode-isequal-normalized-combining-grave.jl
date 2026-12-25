using Unicode

cc_grave = Unicode.combining_class(0x0300)
cc_acute = Unicode.combining_class(0x0301)
println("Unicode.combining_class(0x0300) = ", repr(cc_grave), " (expected 0x00e6 / 230)")
println("Unicode.combining_class(0x0301) = ", repr(cc_acute))

s1 = "a\u0300\u0323"
s2 = "a\u0323\u0300"
eq_nfd = Unicode.normalize(s1, :NFD) == Unicode.normalize(s2, :NFD)
eq_norm = isequal_normalized(s1, s2)
println("normalize(\"a\\u0300\\u0323\", :NFD) == normalize(\"a\\u0323\\u0300\", :NFD) => ", eq_nfd)
println("isequal_normalized(\"a\\u0300\\u0323\", \"a\\u0323\\u0300\") => ", eq_norm)

p1 = "à\u0323"
p2 = "ạ\u0300"
peq_nfc = Unicode.normalize(p1, :NFC) == Unicode.normalize(p2, :NFC)
peq_norm = isequal_normalized(p1, p2)
println("normalize(\"à\\u0323\", :NFC) == normalize(\"ạ\\u0300\", :NFC) => ", peq_nfc)
println("isequal_normalized(\"à\\u0323\", \"ạ\\u0300\") => ", peq_norm)

if cc_grave == 0 && eq_nfd && !eq_norm && peq_nfc && !peq_norm
    println("REPRODUCED unicode-isequal-normalized-combining-grave")
end
