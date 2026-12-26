# Loading a package image throws an AssertionError when one of its methods holds a GlobalRef to a
# binding of `Main` and that binding was defined in this session. The load-time source scan runs
# with `image_backedges_only`, and `_scan_method_source!` asserts that no binding changed then
# (Compiler/src/bindinginvalidations.jl:318). A binding of `Main` can change without
# any image binding being replaced.
id = "compiler-bi-main-globalref-load-assert"

dir = mktempdir()
depot = mktempdir()
mkpath(joinpath(dir, "CBMPkg", "src"))
write(joinpath(dir, "CBMPkg", "src", "CBMPkg.jl"), """
    module CBMPkg
    macro setting()
        GlobalRef(Main, :CBM_SETTING)   # read a setting the user may define in Main
    end
    setting(default) = isdefined(Main, :CBM_SETTING) ? @setting() : default
    end
    """)
write(joinpath(dir, "CBMPkg", "Project.toml"),
      "name = \"CBMPkg\"\nuuid = \"$(Base.UUID(hash("CBMPkg") % UInt128))\"\n")
pushfirst!(DEPOT_PATH, depot)
pushfirst!(LOAD_PATH, dir)
jl = Base.julia_cmd()
run(`$jl --startup-file=no -e "pushfirst!(DEPOT_PATH, $(repr(depot))); pushfirst!(LOAD_PATH, $(repr(dir))); using CBMPkg; println(CBMPkg.setting(1))"`)

const CBM_SETTING = 5
err = try
    @eval using CBMPkg
    println("setting = ", @eval CBMPkg.setting(1))
    nothing
catch e
    e
end
println("load error: ", err === nothing ? "none" : first(sprint(showerror, err), 120))
println(err === nothing ? "NOT REPRODUCED $id" : "REPRODUCED $id")
