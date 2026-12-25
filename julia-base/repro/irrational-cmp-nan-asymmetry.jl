forward = cmp(π, NaN)
reverse = cmp(NaN, π)
println("cmp(π, NaN) = ", forward)
println("cmp(NaN, π) = ", reverse)
if forward != -reverse
    println("REPRODUCED irrational-cmp-nan-asymmetry")
else
    println("NO MISMATCH")
end
