# _materialize_inference_edges! (Compiler/src/stmtinfo.jl:118-136) drops a dispatch edge to a
# code instance that an earlier lookup group already lists. The group only checks the call
# signature it was recorded for. The dispatch edge checks the whole signature of the target,
# which can be wider. The function runs for callers that use a local inference proof.
id = "compiler-edges-group-covers-wider-target"

dir = mktempdir()
depot = mktempdir()
for (name, src) in (
    "CEGDep" => """
        module CEGDep
        Base.@nospecializeinfer @noinline h(@nospecialize(x)) = 1
        pick(flag, x) = flag ? sum(i -> i * x, 1:3) : "a"
        end
        """,
    "CEGUse" => """
        module CEGUse
        using CEGDep: h, pick
        # `r[]` has the inferred type Any, so `h(r[])` is a call of Tuple{typeof(h), Any}
        noproof(x::Int, r) = (h(x), h(r[]))
        narrow_first(x::Int, r) = (h(x), h(r[]), pick(true, x))
        wide_first(x::Int, r) = (h(r[]), h(x), pick(true, x))
        for f in (noproof, narrow_first, wide_first)
            precompile(f, (Int, Base.RefValue{Any}))
        end
        end
        """)
    mkpath(joinpath(dir, name, "src"))
    write(joinpath(dir, name, "src", name * ".jl"), src)
    write(joinpath(dir, name, "Project.toml"),
          "name = \"$name\"\nuuid = \"$(Base.UUID(hash(name) % UInt128))\"\n" *
          (name == "CEGUse" ? "[deps]\nCEGDep = \"$(Base.UUID(hash("CEGDep") % UInt128))\"\n" : ""))
end
pushfirst!(DEPOT_PATH, depot)
pushfirst!(LOAD_PATH, dir)
jl = Base.julia_cmd()
run(`$jl --startup-file=no -e "pushfirst!(DEPOT_PATH, $(repr(depot))); pushfirst!(LOAD_PATH, $(repr(dir))); using CEGUse"`)

@eval using CEGDep
@eval CEGDep h(x::String) = 2      # before CEGUse is loaded
@eval using CEGUse
r = Ref{Any}("a")
expected = @eval CEGDep.h($r[])
got = @eval (noproof = CEGUse.noproof(1, $r)[2], narrow_first = CEGUse.narrow_first(1, $r)[2],
             wide_first = CEGUse.wide_first(1, $r)[1])
println("h(\"a\") = ", expected)
println("h(r[]) in the cached callers: ", got)
println(got.narrow_first == expected ? "NOT REPRODUCED $id" : "REPRODUCED $id")
