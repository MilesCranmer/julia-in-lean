# `export x, y` throws an AssertionError and leaves a module that is `using` this one without `y`.
module A; x = 1; end
module Compat; import ..A: x as y; export y; end
module U
using ..A
f() = y
end
isdefined(U, :y)                    # the lookup caches that `U.y` is not defined yet

@eval A using ..Compat
err = try @eval(A, export x, y); nothing catch e; e end
println("export x, y: ", err === nothing ? "ok" : first(split(sprint(showerror, err), "\n")))
exported = Base.isexported(A, :x) && Base.isexported(A, :y)
inA, inU = isdefined(A, :y), isdefined(U, :y)
call = try U.f() catch e; e end
println("exported = ", exported, ", isdefined(A, :y) = ", inA, ", isdefined(U, :y) = ", inU,
        ", U.f() = ", call isa Exception ? typeof(call) : call)

# The same with two statements works.
module A2; x = 1; end
module Compat2; import ..A2: x as y; export y; end
module U2; using ..A2; end
isdefined(U2, :y)
@eval A2 using ..Compat2
@eval A2 export x
@eval A2 export y
println("with two statements: isdefined(U2, :y) = ", isdefined(U2, :y))

if err !== nothing && exported && inA && !inU && call isa UndefVarError && isdefined(U2, :y)
    println("REPRODUCED module-export-several-names-throws")
end
