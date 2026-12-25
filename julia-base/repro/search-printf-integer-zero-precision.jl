using Printf
id = "search-printf-integer-zero-precision"
value = BigInt(0) # Exact carrier of the Lean witness.
actual = Printf.format(Printf.Format("%.0d"), value)
macro_result = @sprintf("%.0d", value)
ordinary = Printf.format(Printf.Format("%.0d"), 0)
println("Julia ", VERSION, "; format=%.0d; value=BigInt(0)")
println("actual=", repr(actual), "; macro=", repr(macro_result), "; ordinary Int=", repr(ordinary))
println(actual == "0" && macro_result == "0" && ordinary == "0" ? "REPRODUCED " * id : "NOT_REPRODUCED " * id)
