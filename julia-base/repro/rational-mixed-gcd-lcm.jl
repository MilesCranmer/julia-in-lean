x = Int8(-128) // Int8(1)
y = UInt8(2) // UInt8(1)

gcd_result = try
    gcd(x, y)
catch err
    nameof(typeof(err))
end
lcm_result = try
    lcm(x, y)
catch err
    nameof(typeof(err))
end

println("gcd(x, y) = ", gcd_result, " (expected 2//1)")
println("lcm(x, y) = ", lcm_result, " (expected 128//1)")
if gcd_result === :InexactError && lcm_result === :InexactError
    println("REPRODUCED rational-mixed-gcd-lcm")
else
    println("NOT REPRODUCED rational-mixed-gcd-lcm")
end
