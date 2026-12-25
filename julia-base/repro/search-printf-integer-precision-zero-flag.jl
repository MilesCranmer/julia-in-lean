using Printf
id = "search-printf-integer-precision-zero-flag"
width, value = Int64(5), BigInt(1) # Exact dynamic format and carriers of the Lean witness.
actual = Printf.format(Printf.Format("%0*.0d"), width, value)
control = Printf.format(Printf.Format("%*.0d"), width, value)
macro_result = @sprintf("%0*.0d", width, value)
ordinary = Printf.format(Printf.Format("%05.0d"), 1)
println("Julia ", VERSION, "; format=%0*.0d; width=Int64(5); value=BigInt(1)")
println("actual=", repr(actual), "; without zero flag=", repr(control), "; macro=", repr(macro_result), "; ordinary Int=", repr(ordinary))
matches = actual == "00001" && control == "    1" && macro_result == actual && ordinary == actual
println(matches ? "REPRODUCED " * id : "NOT_REPRODUCED " * id)
