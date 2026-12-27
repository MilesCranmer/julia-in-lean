# `(Any, Int)` matches both types, with `R == DataType`. If the second element of `A` is written as
# `Type{Int}` and not as a variable below it, the result is right.
id = "intersect-diagonal-bounded-type-variable"
println(VERSION, " ", Base.GIT_VERSION_INFO.commit)
D = Tuple{R, R} where R
A = Tuple{Any, T} where T<:Type{Int}
X = Tuple{Core.Typeof(Any), Core.Typeof(Int)}
println("X <: A, D = ", (X <: A, X <: D))
println("typeintersect(A, D) = ", typeintersect(A, D), ", X below it = ", X <: typeintersect(A, D))
println("typeintersect(D, A) = ", typeintersect(D, A), ", X below it = ", X <: typeintersect(D, A))
println("typeintersect(Tuple{Any, Type{Int}}, D) = ", typeintersect(Tuple{Any, Type{Int}}, D))
bad = X <: A && X <: D && !(X <: typeintersect(A, D) && X <: typeintersect(D, A))
println(bad ? "REPRODUCED $id" : "NOT REPRODUCED $id")
