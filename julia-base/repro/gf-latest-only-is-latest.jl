# A dispatch lookup in an older world marks its MethodInstance with METHOD_SIG_LATEST_ONLY, although
# a newer method has taken over the call (`cache_insert` in src/gf.c). When a package is loaded
# later, its precompiled code for that call passes `verify_call` (Compiler/src/reinfer.jl) without a
# lookup, and keeps calling the old method.

dir = mktempdir()
function package(name, id, code, deps="")
    mkpath(joinpath(dir, name, "src"))
    write(joinpath(dir, name, "src", "$name.jl"), code)
    write(joinpath(dir, name, "Project.toml"),
          "name = \"$name\"\nuuid = \"00000000-0000-0000-0000-0000000000$id\"\nversion = \"0.1.0\"\n$deps")
end
package("GfDep", "a1", """
module GfDep
f(x) = 1
f(x, y::Int...) = 0
f(::Int) = 2        # any method that beats f(x), so that f(x) has an interference
end""")
package("GfUser", "a2", """
module GfUser
using GfDep
g() = GfDep.f("a")
precompile(g, ())
end""", "[deps]\nGfDep = \"00000000-0000-0000-0000-0000000000a1\"\n")

script = """
using GfDep
old = Base.get_world_counter()
GfDep.f(::String) = 3
ARGS[1] == "old" && Base.invoke_in_world(old, GfDep.f, "a")  # e.g. a task that still runs
using GfUser
print(Base.invokelatest(GfUser.g), " ", Base.invokelatest(GfDep.f, "a"))
"""
env = ("JULIA_LOAD_PATH" => "$dir:@stdlib", "JULIA_DEPOT_PATH" => joinpath(dir, "depot") * ":")
julia(args...) = addenv(`$(Base.julia_cmd()) --startup-file=no $args`, env...)
run(pipeline(julia("-e", "using GfUser"); stderr=devnull))
control = readchomp(julia("-e", script, "control"))
old = readchomp(julia("-e", script, "old"))
println("GfUser.g() and f(\"a\"): ", control)
println("the same after a call of f(\"a\") in an older world: ", old)
control == "3 3" && old == "1 3" && println("REPRODUCED gf-latest-only-is-latest")
