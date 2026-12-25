# Source: base/rational.jl:204-216, pinned f755f49a9e41380d7da126b3c1db9fe7f83dd027.
# Order preservation follows from the manual Numerical Conversions nearest-value rule.
const id = "search-rational-conversion-monotone"
x = 9007199254740995 // 9007199254740996
y = 9007199254740997 // 9007199254740998
matched = false
try
    a, b = Float64(x), Float64(y)
    global matched = x < y && a == 1.0 && b == prevfloat(prevfloat(1.0)) && a > b
    println("Julia ", VERSION, ": x<y=", x < y, ", Float64(x)=", repr(a), ", Float64(y)=", repr(b))
catch e
    println(typeof(e), ": ", sprint(showerror, e))
end
println(matched ? "REPRODUCED $id" : "NOT_REPRODUCED $id")
