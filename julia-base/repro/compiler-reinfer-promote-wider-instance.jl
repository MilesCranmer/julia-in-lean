# verify_call (Compiler/src/reinfer.jl:934) marks the method instance of a lookup group with
# METHOD_SIG_LATEST_ONLY when the lookup of the group's signature still gives only its method.
# The bit speaks about the whole signature of the instance, which can be wider. A later edge to
# the instance is then accepted without a check (expected_dominates_sig).
id = "compiler-reinfer-promote-wider-instance"

dir = mktempdir()
depot = mktempdir()
for (name, src) in (
    "CPWDep" => """
        module CPWDep
        Base.@nospecializeinfer @noinline h(@nospecialize(x)) = 1
        end
        """,
    "CPWUse" => """
        module CPWUse
        using CPWDep: h
        # `r[]` has the inferred type Any, so `h(r[])` is a call of Tuple{typeof(h), Any}
        both(x::Int, r) = (h(x), h(r[]))
        wide_only(r) = h(r[])
        precompile(both, (Int, Base.RefValue{Any}))
        precompile(wide_only, (Base.RefValue{Any},))
        end
        """)
    mkpath(joinpath(dir, name, "src"))
    write(joinpath(dir, name, "src", name * ".jl"), src)
    write(joinpath(dir, name, "Project.toml"),
          "name = \"$name\"\nuuid = \"$(Base.UUID(hash(name) % UInt128))\"\n" *
          (name == "CPWUse" ? "[deps]\nCPWDep = \"$(Base.UUID(hash("CPWDep") % UInt128))\"\n" : ""))
end
pushfirst!(DEPOT_PATH, depot)
pushfirst!(LOAD_PATH, dir)
jl = Base.julia_cmd()
run(`$jl --startup-file=no -e "pushfirst!(DEPOT_PATH, $(repr(depot))); pushfirst!(LOAD_PATH, $(repr(dir))); using CPWUse"`)

@eval using CPWDep
# Before CPWUse is loaded. With more than 8 methods in the interference set of h(::Any),
# verify_call uses the full lookup, the path that sets the bit.
@eval CPWDep h(x::String) = 2
for T in (Symbol, Char, Bool, Float64, Float32, UInt8, UInt16, UInt32)
    @eval CPWDep h(x::$T) = 3
end
@eval using CPWUse
r = Ref{Any}("a")
expected = @eval CPWDep.h($r[])
got = @eval CPWUse.both(1, $r)[2]
println("h(\"a\") = ", expected)
println("h(r[]) in the cached caller: ", got, ", in a caller without h(x::Int): ",
        @eval(CPWUse.wide_only($r)))
println(got == expected ? "NOT REPRODUCED $id" : "REPRODUCED $id")
