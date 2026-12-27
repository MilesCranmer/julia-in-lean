# `f(::Vector{Vector{<:V}}, ::Vector{V}) where V` has no method for `V == Vector{<:Real}`,
# but the same method with its arguments swapped has one.
const id = "subtype-bound-variable-argument-order"
println(VERSION, " ", Base.GIT_VERSION_INFO.commit)
f(xs::Vector{Vector{<:V}}, x::Vector{V}) where V = V
g(x::Vector{V}, xs::Vector{Vector{<:V}}) where V = V
struct Registry{V}
    types::Vector{Type{<:V}}
    values::Vector{V}
end
show_call(h, args...) = try string(h(args...)) catch e; e isa MethodError ? "MethodError" : rethrow() end
x = Vector{<:Real}[]
xs = Vector{<:Vector{<:Real}}[]
swapped = show_call(g, x, xs)
got = show_call(f, xs, x)
println("g(x, xs) = ", swapped)
println("f(xs, x) = ", got)
println("Registry of Vector{<:Real}: ", show_call(typeof ∘ Registry, Type{<:Vector{<:Real}}[Vector{Int}], Vector{<:Real}[[1]]))
println("Registry of Real: ", show_call(typeof ∘ Registry, Type{<:Real}[Int], Real[1]))
println(got == "MethodError" && swapped == "Vector{<:Real}" ? "REPRODUCED $id" : "NOT REPRODUCED $id")
