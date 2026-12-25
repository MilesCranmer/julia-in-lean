id = "range-char-reverse-malformed-endpoint"
a = reinterpret(Char, UInt32(0x61620000))
r = a:1:'b'
q = reverse(r)
raw_r = reinterpret.(UInt32, collect(r))
raw_q = reinterpret.(UInt32, collect(q))
raw_reversed = reinterpret.(UInt32, reverse(collect(r)))
control = collect(reverse('a':1:'c')) == reverse(collect('a':1:'c'))

println("isvalid(a) = ", isvalid(a))
println("typeof(r) = ", typeof(r), ", length(r) = ", length(r))
println("raw collect(r) = ", raw_r)
println("raw collect(reverse(r)) = ", raw_q)
println("raw reverse(collect(r)) = ", raw_reversed)
println("collect(reverse(r)) == reverse(collect(r)) = ",
        collect(q) == reverse(collect(r)))
println("control valid Char range reversal = ", control)

reproduced =
    !isvalid(a) && length(r) == 2 &&
    raw_r == UInt32[0x61620000, 0x62000000] &&
    raw_q == UInt32[0x62000000, 0x61000000] &&
    raw_reversed == UInt32[0x62000000, 0x61620000] &&
    collect(q) != reverse(collect(r)) && control
println((reproduced ? "REPRODUCED " : "NOT_REPRODUCED ") * id)
