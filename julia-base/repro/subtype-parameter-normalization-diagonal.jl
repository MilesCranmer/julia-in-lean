# As a parameter of another type, `P` becomes `Tuple{T,T} where T`, which has fewer instances.
const id = "subtype-parameter-normalization-diagonal"
println(VERSION, " ", Base.GIT_VERSION_INFO.commit)
const P = Tuple{T,S} where {T, S<:T}
f(x::P) = 1
attempt(h) = try string(h()) catch e; string(nameof(typeof(e))) end
x = (1, "a")
println("x isa P = ", x isa P)
println("Vector{P} = ", Vector{P})
println("eltype(Vector{P}) == P = ", eltype(Vector{P}) == P)
got = attempt(() -> f(x))
println("f(x) = ", got)
println("P[x] = ", attempt(() -> P[x]))
println("Dict{Int,P}(1 => x) = ", attempt(() -> Dict{Int,P}(1 => x)))
println(x isa P && got == "MethodError" ? "REPRODUCED $id" : "NOT REPRODUCED $id")
