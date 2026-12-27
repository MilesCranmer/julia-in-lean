# The type of a keyword uses a type variable that the positional arguments of this call do not fix.
f(x::Union{T,Nothing}; init::T=0) where {T} = (x, init, T)
g(xs::T...; init::T=0) where {T} = (xs, init, T)
println("f(nothing) = ", f(nothing))
println("g() = ", g())
r1 = try f(nothing; init=1) catch e; e end
r2 = try g(; init=1) catch e; e end
println("f(nothing; init=1) = ", r1 isa Exception ? sprint(showerror, r1) : r1)
println("g(; init=1) = ", r2 isa Exception ? sprint(showerror, r2) : r2)
r1 isa UndefVarError && r2 isa UndefVarError && println("REPRODUCED lowering-kw-check-unbound-sparam")
