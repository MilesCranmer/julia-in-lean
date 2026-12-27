# A default value uses a type variable that only the bound of another type variable mentions.
# `f(0)` must do the same as `f(0, [1])`: `S` is `Int` in both.
const S = "global S"
f(a, v::V=[1], t=S) where {S, V<:Vector{S}} = t
r1 = try f(0) catch e; e end
r2 = f(0, [1])
println("f(0) = ", repr(r1 isa Exception ? typeof(r1) : r1))
println("f(0, [1]) = ", r2)
r1 !== r2 && r2 === Int && println("REPRODUCED lowering-default-sparam-bound")
