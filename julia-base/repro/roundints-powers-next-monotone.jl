# base/intfuncs.jl:626-631 promises the smallest power no smaller than x.
# Same counterexample as the new general Lean monotonicity property.
id = "roundints-powers-next-monotone"
println("Julia ", VERSION, " commit ", Base.GIT_VERSION_INFO.commit)
function check_monotone_boundary(T)
    exponent = 8*sizeof(T) - (T <: Signed ? 2 : 1)
    x = T(big(1) << exponent)
    y = x + one(T)
    a, b = nextpow(2, x), nextpow(2, y)
    expected = T <: Signed ? typemin(T) : zero(T)
    println(T, ": x=", x, " y=", y, " nextpow(2,x)=", a, " nextpow(2,y)=", b)
    return a == x && b == expected && a > b
end
checks = map(check_monotone_boundary,
    (Int8, UInt8, Int16, UInt16, Int32, UInt32, Int64, UInt64, Int128, UInt128))
println(all(checks) ? "REPRODUCED $id" : "NOT_REPRODUCED $id")
