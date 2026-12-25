a = [-5, 0, 1]
b = UInt[0, 1, 2]

err_ab = try intersect(a, b); nothing catch e; e end
res_ba = intersect(b, a)
res_sets = intersect(Set(a), Set(b))
res_rng = intersect(a, UInt(0):UInt(2))
err_disj = try intersect([-5, -4], UInt[0, 1]); nothing catch e; e end
res_disj_rev = intersect(UInt[0, 1], [-5, -4])

println("intersect([-5, 0, 1], UInt[0, 1, 2])         = ", typeof(err_ab), ": ", sprint(showerror, err_ab))
println("intersect(UInt[0, 1, 2], [-5, 0, 1])         = ", repr(res_ba))
println("intersect(Set([-5, 0, 1]), Set(UInt[0,1,2])) = ", repr(res_sets))
println("intersect([-5, 0, 1], UInt(0):UInt(2))       = ", repr(res_rng))
println("intersect([-5, -4], UInt[0, 1])              = ", typeof(err_disj), ": ", sprint(showerror, err_disj))
println("intersect(UInt[0, 1], [-5, -4])              = ", repr(res_disj_rev))

if err_ab isa InexactError && res_ba == UInt[0, 1] && res_sets == Set(UInt[0, 1]) &&
        res_rng == UInt[0, 1] && err_disj isa InexactError && res_disj_rev == UInt[]
    println("REPRODUCED array-intersect-signed-unsigned-inexact")
end
