# `(Int, String)` matches both `Tuple{Type{<:Real}, Any}` and `Tuple{R, R} where R`, with
# `R == DataType`. `typeintersect` of the two types only has pairs of types below `Real`.
id = "intersect-diagonal-type-argument"
println(VERSION, " ", Base.GIT_VERSION_INFO.commit)
@noinline second(x::R, y::R) where {R} = y
struct Pair1; x::Type{<:Real}; y::Any; end
f(p) = second(p.x, p.y) isa Type{<:Real}
println("typeintersect = ", typeintersect(Tuple{Type{T}, Any} where T<:Real, Tuple{R, R} where R))
got = f(Pair1(Int, String))
println("second(Int, String) isa Type{<:Real} = ", got, " in compiled code, ",
        second(Int, String) isa Type{<:Real}, " outside it")
println(got ? "REPRODUCED $id" : "NOT REPRODUCED $id")
