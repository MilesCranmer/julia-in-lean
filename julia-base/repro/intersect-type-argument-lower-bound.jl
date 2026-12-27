# `typeintersect(Tuple{Vector{R}, R} where R, Tuple{Vector, Type{Int}})` must contain the call
# `(DataType[], Int)`, whose `R` is `DataType`. It has the lower bound `R >: Type{Int}` instead, and
# `Type{Int} <: DataType` is false. If the argument is `Type{S}` with a variable, the bound is
# `S >: Type{S}`. `intersect_unionall_` takes that for a contradiction and returns `Union{}`.
id = "intersect-type-argument-lower-bound"
println(VERSION, " ", Base.GIT_VERSION_INFO.commit)

# 1. A compiled call takes the wrong branch.
@noinline addto!(v::Vector{R}, x::R) where {R} = (push!(v, x); v)
struct Task1; v::Vector; x::Type{Int}; end
isdt(t) = addto!(t.v, t.x) isa Vector{DataType}
A = typeintersect(Tuple{Vector{R}, R} where R, Tuple{Vector, Type{Int}})
got = isdt(Task1(DataType[], Int))
println("typeintersect = ", A)
println("addto!(DataType[], Int) isa Vector{DataType} = ", got, " in compiled code, ",
        addto!(DataType[], Int) isa Vector{DataType}, " outside it")

# 2. Two methods that both match, one of them more specific: the last one defined is called.
f(::Type{S}, ::S) where {S} = "S"
f(::Type{S}, ::Type{S}) where {S} = "Type{S}"
g(::Type{S}, ::Type{S}) where {S} = "Type{S}"
g(::Type{S}, ::S) where {S} = "S"
B = typeintersect(Tuple{Type{S}, S} where S, Tuple{Type{S}, Type{S}} where S)
println("typeintersect = ", B)
println("f(Any, Any) = ", f(Any, Any), ", g(Any, Any) = ", g(Any, Any))
println(!got || f(Any, Any) != g(Any, Any) ? "REPRODUCED $id" : "NOT REPRODUCED $id")
