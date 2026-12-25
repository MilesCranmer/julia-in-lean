a = 1 / 16_100_003
s = 12_000_001 / 14_000_009
b = 1 / 16_777_213
r = a:s:b
control = 2.0:s:1.0

println("a = ", a, ", s = ", s, ", b = ", b)
println("a > b = ", a > b, ", s > 0 = ", s > 0)
println("length(r) = ", length(r))
println("isempty(r) = ", isempty(r))
println("collect(r) = ", collect(r))
println("control length(2.0:s:1.0) = ", length(control))

a > b && s > 0 && length(r) == 1 && !isempty(r) && collect(r) == [a] &&
    isempty(control) && println("REPRODUCED floatranges-colon-rational-overflow-nonempty")
