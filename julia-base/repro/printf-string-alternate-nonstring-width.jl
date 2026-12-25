using Printf

r1 = @sprintf("%#5s", 123)
r2 = @sprintf("%#-5s", 123)
r3 = @sprintf("%#5s", [1])
r_sym = @sprintf("%#5s", :ab)
r_str = @sprintf("%#5s", "a")

println("@sprintf(\"%#5s\", 123)  => ", repr(r1), " (textwidth=", textwidth(r1), ", expected 5)")
println("@sprintf(\"%#-5s\", 123) => ", repr(r2), " (textwidth=", textwidth(r2), ", expected 5)")
println("@sprintf(\"%#5s\", [1])  => ", repr(r3), " (textwidth=", textwidth(r3), ", expected 5)")
println("@sprintf(\"%#5s\", :ab)  => ", repr(r_sym), " (textwidth=", textwidth(r_sym), ")")
println("@sprintf(\"%#5s\", \"a\")  => ", repr(r_str), " (textwidth=", textwidth(r_str), ")")

if r1 == " 123" && textwidth(r1) == 4 &&
   r2 == "123 " && textwidth(r2) == 4 &&
   r3 == " [1]" && textwidth(r3) == 4
    println("REPRODUCED printf-string-alternate-nonstring-width")
end
