# Exact general-base counterexample from the Lean property, with a valid
# mathematical ceiling-log seed. The final overflow check misses a result
# that is increasing relative to the prior wrapped value but still below x.
id = "roundints-powers-next-lower-bound"
a, x = Int8(7), Int8(100)
r = nextpow(a, x)
n = ceil(Int, log(a, x))
println("Julia ", VERSION, " commit ", Base.GIT_VERSION_INFO.commit)
println("base=", a, " input=", x, " ceil log=", n, " result=", r,
    " candidates=", (a^(n-1), a^n, a^(n+1)))
println(r == Int8(97) && n == 3 && r < x ? "REPRODUCED $id" : "NOT_REPRODUCED $id")
