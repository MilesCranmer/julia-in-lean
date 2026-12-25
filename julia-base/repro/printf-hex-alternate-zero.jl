using Printf
lower = @sprintf("%#x", UInt32(0))
upper = @sprintf("%#X", UInt32(0))
println("%#x zero = ", repr(lower), "; C99 expected ", repr("0"))
println("%#X zero = ", repr(upper), "; C99 expected ", repr("0"))
lower == "0x0" && upper == "0X0" && println("REPRODUCED printf-hex-alternate-zero")

big_zero = @sprintf("%#x", big(0))
println("%#x big(0) = ", repr(big_zero), "; C99 expected ", repr("0"))
big_zero == "0x0" && println("REPRODUCED search-printf-hex-zero-prefix")
