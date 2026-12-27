# `(nothing, 1)` is in both types: `N` is `Int`. In one order `typeintersect` gives a type whose
# elements all have the same type.
id = "intersect-union-variable-order"
println(VERSION, " ", Base.GIT_VERSION_INFO.commit)
const Opt = Tuple{Vararg{Union{Nothing, N}}} where N
const Ints = Tuple{Vararg{Union{Nothing, Integer}}}
const Same = Tuple{Vararg{N}} where N
x = (nothing, 1)
println("x isa Opt, Ints, Same = ", (x isa Opt, x isa Ints, x isa Same))
println("typeintersect(Opt, Ints) = ", typeintersect(Opt, Ints))
println("typeintersect(Ints, Opt) = ", typeintersect(Ints, Opt))
struct Holder; t::Opt; end
f(h) = (h.t::Ints) isa Same
got = f(Holder(x))
println("x isa Same = ", got, " in compiled code")
bad = !(typeof(x) <: typeintersect(Opt, Ints))
println(bad || got ? "REPRODUCED $id" : "NOT REPRODUCED $id")
