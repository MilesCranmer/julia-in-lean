# `A <: B` and `B <: C`, but not `A <: C`: the diagonal rule for the variable of `C` is lost.
# Inference uses `B <: C` and folds `s.p isa C` to `true`.
const id = "csubtype-trans"
println(VERSION, " ", Base.GIT_VERSION_INFO.commit)
const A = Vector{Tuple{Any,Any,Vector{Any}}}
const B = Vector{<:(Tuple{T,T,Vector{T}} where T)}
const C = Vector{<:(Tuple{T,T,Any} where T)}
struct S
    p::B
end
inC(s::S) = s.p isa C
println("A <: B = ", A <: B, ", B <: C = ", B <: C, ", A <: C = ", A <: C)
got = inC(S(A()))
println("A() isa C = ", A() isa C, ", S(A()).p isa C in a function = ", got)
println((A <: B) && (B <: C) && !(A <: C) && got ? "REPRODUCED $id" : "NOT REPRODUCED $id")
