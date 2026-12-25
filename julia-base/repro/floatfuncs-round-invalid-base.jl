for x in (1.25, big"1.25")
    base_one = round(x; digits=1, base=1)
    base_zero = round(x; digits=1, base=0)
    control = round(x; digits=1, base=10)
    println(typeof(x), ": round(1.25; digits=1, base=1) = ", repr(base_one))
    println(typeof(x), ": round(1.25; digits=1, base=0) = ", repr(base_zero))
    println(typeof(x), ": round(1.25; digits=1, base=10) = ", repr(control))
    @assert base_one == 1 && base_zero == x && 1.19 < control < 1.21
end
println("REPRODUCED floatfuncs-round-invalid-base")
