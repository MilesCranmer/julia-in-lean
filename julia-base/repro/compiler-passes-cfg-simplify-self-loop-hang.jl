# The compiler does not return for a call whose inlined callee has an empty endless loop that two
# branches jump to. In cfg_simplify! (Compiler/src/ssair/passes.jl:2521-2525) the dropped block pushes
# its successor, which is itself, onto the worklist, again and again. The call runs in a child
# process that is stopped after 40 seconds. `g(false, false)` never enters the loop.
id = "compiler-passes-cfg-simplify-self-loop-hang"
code = """
@noinline ask(x) = Base.inferencebarrier(x)::Bool
Base.@constprop :aggressive @inline function f(a, b, n)
    ask(a) && @goto dead
    ask(b) && @goto dead
    return n + 1
    @label dead
    @goto dead
end
g(a, b) = f(a, b, 3)
println("start"); flush(stdout)
println(g(false, false))
"""
out = tempname()
p = run(pipeline(`$(Base.julia_cmd()) --startup-file=no -e $code`; stdout=out, stderr=devnull); wait=false)
timedwait(() -> !process_running(p), 40.0)
hung = process_running(p)
hung && kill(p, Base.SIGKILL)
wait(p)
got = read(out, String)
println("child printed ", repr(got), hung ? " and was still compiling after 40 s" : " and ended")
println(hung && got == "start\n" ? "REPRODUCED $id" : "NOT REPRODUCED $id")
