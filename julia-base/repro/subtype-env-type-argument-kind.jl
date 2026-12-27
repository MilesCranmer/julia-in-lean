# For the call `kind(x::Type{Int})` the matching static parameter is `T == DataType`, the type of the
# argument. `jl_subtype_env` returns the value `Type{Int}`, and inference takes it as the exact value.
id = "subtype-env-type-argument-kind"
println(VERSION, " ", Base.GIT_VERSION_INFO.commit)
@noinline isdt(x::T) where {T} = T === DataType
f(r) = isdt(r[])
m = only(Base._methods(isdt, Tuple{Type{Int}}, -1, Base.get_world_counter()))
println("static parameters of the match = ", m.sparams)
got = f(Ref{Type{Int}}(Int))
println("isdt(Int) = ", got, " in compiled code, ", isdt(Int), " outside it")
println(got ? "NOT REPRODUCED $id" : "REPRODUCED $id")
