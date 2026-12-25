a = 1_234_567 / 1_701
s = -37 / 10_000_001
n = 2^28 + 1
start_range = range(a; step=s, length=n)
stop_range = range(; stop=a, step=-s, length=n)
control_start = first(range(a; step=s, length=2^27))

println("a = ", repr(a), ", s = ", repr(s), ", n = ", n)
println("first(range(a; step=s, length=n)) = ", repr(first(start_range)))
println("first(start_range) == a = ", first(start_range) == a)
println("start_range[1] == a = ", start_range[1] == a)
println("last(range(; stop=a, step=-s, length=n)) = ", repr(last(stop_range)))
println("last(stop_range) == a = ", last(stop_range) == a)
println("offset = ", start_range.offset, ", ref = ", start_range.ref,
        ", step = ", start_range.step)
println("control first(range(a; step=s, length=2^27)) == a = ",
        control_start == a)

endpoint_bug =
    first(start_range) != a && start_range[1] != a &&
    last(stop_range) != a && control_start == a

start = Float64(pi)
step = 0.1
k = 22
colon_range = start:step:5.3
length_range = range(start; step=step, length=k)
want = setprecision(BigFloat, 256) do
    Float64(BigFloat(start) + (k - 1) * BigFloat(step))
end
colon_got = colon_range[k]
length_got = length_range[k]

println("(pi:0.1:5.3)[22] = ", repr(colon_got))
println("range(pi; step=0.1, length=22)[22] = ", repr(length_got))
println("correctly rounded = ", repr(want))
println("colon step.hi = ", repr(colon_range.step.hi),
        ", step.lo = ", repr(colon_range.step.lo),
        ", offset = ", colon_range.offset)

index_bug =
    colon_got == length_got && colon_got != want && nextfloat(colon_got) == want
endpoint_bug && index_bug &&
    println("REPRODUCED floatranges-high-product-double-rounding")
