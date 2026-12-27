# A trailing `Vararg` can be empty, and then its element type says nothing about the variables.
# `typeintersect` only tries that when the element types have nothing in common.
id = "intersect-empty-trailing-vararg"
println(VERSION, " ", Base.GIT_VERSION_INFO.commit)

# 1. The result of a call is inferred as `Int`. Compiled code then reads any value as an `Int`.
println("typeintersect = ", typeintersect(Tuple{Any, Vararg{Int}}, Tuple{Vararg{T}} where T))
@noinline first_of(x::T, ::T...) where {T} = x
f(r, xs) = first_of(r[], xs...)
got = f(Ref{Any}("a"), Int[])
bits = f(Ref{Any}(1.5), Int[])
println("inferred ", Base.infer_return_type(f, Tuple{Base.RefValue{Any}, Vector{Int}}))
println("first_of(\"a\") = ", repr(got), ", first_of(1.5) = ", repr(bits), " in compiled code, ",
        repr(first_of("a")), " and ", repr(first_of(1.5)), " outside it")

# 2. Method lookup drops a method. The more specific method covers the part that is left.
S = Tuple{Any, Any, Vararg{Real}}
D = Tuple{Real, Vararg{T}} where T<:Union{Int64, String}
X = Tuple{Int64, String}
println("X <: S, D = ", (X <: S, X <: D), ", typeintersect(S, D) = ", typeintersect(S, D))
@noinline g(x::Real, y::Int64...) = 1
@noinline g(x::Real, y::T...) where {T<:Union{Int64, String}} = "second"
h(r, xs) = g(1, r[], xs...)
wrong = h(Ref{Any}("a"), Real[])
println("g(1, \"a\") = ", repr(wrong), " in compiled code, ", repr(g(1, "a")), " outside it")

println(got === "a" && wrong == "second" ? "NOT REPRODUCED $id" : "REPRODUCED $id")
