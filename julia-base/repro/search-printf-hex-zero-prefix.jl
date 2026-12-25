using Printf
id = "search-printf-hex-zero-prefix"
value = BigInt(0) # Exact carrier of the Lean witness.
actual = Printf.format(Printf.Format("%#x"), value)
control = Printf.format(Printf.Format("%x"), value)
macro_result = @sprintf("%#x", value)
ordinary = Printf.format(Printf.Format("%#x"), 0)
println("Julia ", VERSION, "; format=%#x; value=BigInt(0)")
println("actual=", repr(actual), "; without alternate form=", repr(control), "; macro=", repr(macro_result), "; ordinary Int=", repr(ordinary))
matches = actual == "0x0" && control == "0" && macro_result == actual && ordinary == actual
println(matches ? "REPRODUCED " * id : "NOT_REPRODUCED " * id)
