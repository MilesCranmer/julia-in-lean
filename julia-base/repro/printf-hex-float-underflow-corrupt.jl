using Printf

x = 1 // big(2)^1100
nx = -x

println("Float64(x)  = ", Float64(x), " (x == 0 is ", x == 0, ")")
println("Float64(nx) = ", Float64(nx), " (nx == 0 is ", nx == 0, ")")

s_a    = @sprintf("%a", x)
s_A    = @sprintf("%A", x)
s_na   = @sprintf("%a", nx)
s_p0   = @sprintf("%.0a", x)
s_p5   = @sprintf("%.5a", x)
s_z10  = @sprintf("%010a", x)
s_plus = @sprintf("%+a", x)
s_f    = @sprintf("%f", x)
s_e    = @sprintf("%e", x)
s_g    = @sprintf("%g", x)

println("@sprintf(\"%a\", x)     = ", repr(s_a), " (expected ", repr(@sprintf("%a", Float64(x))), ")")
println("@sprintf(\"%A\", x)     = ", repr(s_A), " (expected ", repr(@sprintf("%A", Float64(x))), ")")
println("@sprintf(\"%a\", -x)    = ", repr(s_na), " (expected ", repr(@sprintf("%a", Float64(nx))), ")")
println("@sprintf(\"%.0a\", x)   = ", repr(s_p0), " (expected ", repr(@sprintf("%.0a", Float64(x))), ")")
println("@sprintf(\"%.5a\", x)   = ", repr(s_p5), " (expected ", repr(@sprintf("%.5a", Float64(x))), ")")
println("@sprintf(\"%010a\", x)  = ", repr(s_z10), " (expected ", repr(@sprintf("%010a", Float64(x))), ")")
println("@sprintf(\"%+a\", x)    = ", repr(s_plus), " (expected ", repr(@sprintf("%+a", Float64(x))), ")")
println("Control %f/%e/%g      = ", repr(s_f), ", ", repr(s_e), ", ", repr(s_g))

if s_a == "p-1" && s_A == "P-1" && s_na == "-p-1" &&
   s_p0 == "0xp-1" && s_p5 == "0x000000p-1" && s_z10 == "p-00000001" &&
   s_plus == "+p-1" && tryparse(Float64, s_a) === nothing
    println("REPRODUCED printf-hex-float-underflow-corrupt")
end
