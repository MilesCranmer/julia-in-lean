# The successful result should be a nonnegative integer power of its base.
# These are the exact inputs of the Lean refutation plus an ordinary Int64
# power-of-two-neighbour case from the wider search grid.
id = "roundints-powers-next-result-is-power"
println("Julia ", VERSION, " commit ", Base.GIT_VERSION_INFO.commit)
a, x = Int8(17), Int8(18)
r = nextpow(a, x)
println("nextpow(Int8(17), Int8(18)) = ", r, "; mathematical next power = ", big(a)^2)
ok = r == Int8(33) && all(big(a)^k != r for k in 0:16)
a64, x64 = Int64(4294967297), Int64(4294967298)
r64 = nextpow(a64, x64)
println("nextpow(", a64, ", ", x64, ") = ", r64, "; mathematical next power = ", big(a64)^2)
println(ok ? "REPRODUCED $id" : "NOT_REPRODUCED $id")
