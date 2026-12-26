# Inference does not return for a call with constant arguments to a function with two loops, when the
# second loop resets a variable to its first value. Phase 2 of ir_abstract_constant_propagation
# (Compiler/src/ssair/irinterp.jl:473-480) finds the constant 3 for the two φ-nodes of `a`.
# reprocess_instruction! returns true for every constant (line 265), also when nothing changed, so
# each φ-node puts the other one on the worklist again and again. The call runs in a child process
# that is stopped after 40 seconds.
id = "compiler-irinterp-terminates"
code = """
Base.@assume_effects :terminates_locally function h(n, k, reset)
    s = 0
    for i in 1:k
        s += i
    end
    a = n
    for i in 1:k
        s += a
        if reset
            a = n
        end
    end
    return s
end
g(k) = h(3, k, true)
println(h(3, 4, true)); flush(stdout)
println(g(4))
"""
out = tempname()
p = run(pipeline(`$(Base.julia_cmd()) --startup-file=no -e $code`; stdout=out, stderr=devnull); wait=false)
timedwait(() -> !process_running(p), 40.0)
hung = process_running(p)
hung && kill(p, Base.SIGKILL)
wait(p)
got = read(out, String)
println("child printed ", repr(got), hung ? " and was still compiling after 40 s" : " and ended")
println(hung && got == "22\n" ? "REPRODUCED $id" : "NOT REPRODUCED $id")
