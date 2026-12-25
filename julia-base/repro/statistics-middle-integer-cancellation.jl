using Statistics

println("VERSION ", VERSION)
for (T, scale) in ((Int64, Int64(10)^18), (Int128, Int128(10)^30))
    x = scale + one(T)
    y = -scale + one(T)
    expected = Float64((big(x) + big(y)) // 2)
    middle_result = middle(x, y)
    median_result = median(T[x, y])
    println("$T middle = ", middle_result)
    println("$T median = ", median_result)
    println("$T expected = ", expected)
    @assert middle_result == median_result == 0.0
    @assert expected == 1.0
end
println("REPRODUCED statistics-middle-integer-cancellation")
