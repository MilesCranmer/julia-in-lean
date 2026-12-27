# `Tuple{S, Vararg{S, S}}` uses `S` as a type and as a length. If the other type fixes the length,
# `typeintersect` tries to use the number as the bound of a type variable and throws.
id = "intersect-value-vararg-length-throws"
println(VERSION, " ", Base.GIT_VERSION_INFO.commit)
# `typeintersect` is declared `@_total_meta`, so a direct call in a `try` block is not caught.
attempt(f, args...) = try
    string(invokelatest(f, args...))
catch e
    e isa TypeError || rethrow()
    "TypeError: got $(repr(e.got))"
end
const A = Tuple{S, Vararg{S, S}} where S
const B = Tuple{T, T} where T
r1 = attempt(typeintersect, A, B)
println("typeintersect(A, B) = ", r1)
println("typeintersect(B, A) = ", attempt(typeintersect, B, A))
f(::Real, ::B) = 1
r2 = attempt(() -> (@eval f(::R, ::Union{A, Vector{String}}) where {R} = 2; "method defined"))
println("f(::R, ::Union{A, Vector{String}}) where R: ", r2)
println(startswith(r1, "TypeError") ? "REPRODUCED $id" : "NOT REPRODUCED $id")
