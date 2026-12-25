using Printf
id = "search-printf-octal-precision-prefix"
precision, value = Int64(3), BigInt(1) # Exact dynamic format and carriers of the Lean witness.
actual = Printf.format(Printf.Format("%#.*o"), precision, value)
control = Printf.format(Printf.Format("%.*o"), precision, value)
plain = Printf.format(Printf.Format("%o"), value)
macro_result = @sprintf("%#.*o", precision, value)
ordinary = Printf.format(Printf.Format("%#.3o"), 1)
println("Julia ", VERSION, "; format=%#.*o; precision=Int64(3); value=BigInt(1)")
println("actual=", repr(actual), "; without alternate form=", repr(control), "; plain=", repr(plain), "; macro=", repr(macro_result), "; ordinary Int=", repr(ordinary))
matches = actual == "0001" && control == "001" && plain == "1" && macro_result == actual && ordinary == actual
println(matches ? "REPRODUCED " * id : "NOT_REPRODUCED " * id)
