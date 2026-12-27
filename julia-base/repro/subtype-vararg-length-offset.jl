# `X <: Z` is true although `X` contains `((1, 2), (1,))` and `Z` does not. Inference uses it
# and folds `s.p isa Z` to `true`.
const id = "subtype-vararg-length-offset"
println(VERSION, " ", Base.GIT_VERSION_INFO.commit)
const X = Tuple{Tuple{Int,Vararg{Int,N}}, NTuple{N,Int}} where N
const Z = Tuple{NTuple{N,Int}, NTuple{N,Int}} where N
struct S
    p::X
end
same_length(s::S) = s.p isa Z
p = ((1, 2), (1,))
println("X <: Z = ", X <: Z)
println("p isa X = ", p isa X, ", p isa Z = ", p isa Z)
got = same_length(S(p))
println("S(p).p isa Z in a function = ", got)
println((X <: Z) && !(p isa Z) && got ? "REPRODUCED $id" : "NOT REPRODUCED $id")
