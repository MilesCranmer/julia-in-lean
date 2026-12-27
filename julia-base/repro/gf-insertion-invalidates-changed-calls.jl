# Defining a method can keep compiled code and dispatch cache entries for calls that it makes
# ambiguous. `is_replacing` (src/gf.c) skips the old winner of a call when another method covers the
# call too, without a check that the old winner beats that other method.
#
# Case 1: the other method is an older definition with the same signature, which a redefinition
#         leaves in the method table.
# Case 2: f(x) is beaten by the old winner, but beats the new method.
# Case 3: the crash. In a new caller with a splat, inference sees the ambiguity and compiles the call
#         as one that never returns. The dispatch cache still has the old method, which returns.
#
# On 1.13 only case 3 is visible: a new lookup there gives the old method too.

outcome(f, args...) = try Base.invokelatest(f, args...) catch e; e isa MethodError ? "MethodError" : rethrow() end

g(::Any, ::Int) = 1
g(::Any, ::Int) = 2         # a redefinition, as Revise or the REPL does it
callg() = g(1, 1)
callg(); g(1, 1)
g(::Int, ::Any) = 3         # g(1, 1) is ambiguous from here on
stale1 = (outcome(callg), outcome(g, 1, 1))

f(x) = 1
f(x::Union{Int,String}, y...) = 2
callf() = f(3)
callf(); f(3)
f(x, y::Int...) = 3         # f(3) is ambiguous from here on
stale2 = (outcome(callf), outcome(f, 3))

Base.drop_all_caches()
fresh1 = (outcome(callg), outcome(g, 1, 1))
fresh2 = (outcome(callf), outcome(f, 3))
println("redefined: compiled caller and dispatch give ", stale1, ", after drop_all_caches ", fresh1)
println("beaten:    compiled caller and dispatch give ", stale2, ", after drop_all_caches ", fresh2)

crash = """
g(::Any, ::Int) = 1
g(::Any, ::Int) = 2
g(1, 1)
g(::Int, ::Any) = 3
r(f, args...) = f(args...)
r(g, 1, 1)
"""
err = IOBuffer()
p = run(pipeline(ignorestatus(`$(Base.julia_cmd()) --startup-file=no -e $crash`); stdout=devnull, stderr=err))
msg = first(split(String(take!(err)) * "\nno output", '\n'; keepempty=false))
println("new caller: exit code ", p.exitcode, ", signal ", p.termsignal, ": ", replace(msg, r"0x[0-9a-f]+" => "0x..."))

changed(stale, fresh) = all(==("MethodError"), fresh) && all(x -> x isa Int, stale)
println("wrong answers: ", changed(stale1, fresh1), " and ", changed(stale2, fresh2))
startswith(msg, "Unreachable reached") &&
    println("REPRODUCED gf-insertion-invalidates-changed-calls")
