c = reinterpret(Char, UInt32(0xc2610000))
s = "\u0080a"

next_match = findnext(==(c), s, 1)
prev_match = findprev(==(c), s, 3)
all_matches = findall(==(c), s)
occurs = occursin(c, s)
membership = c in s
linear_match = any(==(c), s)

println("ncodeunits(c) = ", ncodeunits(c))
println("any(==(c), s) = ", linear_match)
println("findnext/findprev/findall = ", (next_match, prev_match, all_matches))
println("occursin/c in s = ", (occurs, membership))

if ncodeunits(c) == 2 && !linear_match && next_match == 3 && prev_match == 3 &&
    all_matches == [3] && occurs && membership
    println("REPRODUCED strings-search-malformed-char-last-byte")
end
