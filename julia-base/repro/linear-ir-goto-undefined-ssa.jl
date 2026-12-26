# `@goto` into the arguments of a call skips the statements that compute the earlier arguments.
# Lowering accepts it, and the call then reads an SSA value that was never computed.
# The program runs in child processes, since it can crash.
id = "linear-ir-goto-undefined-ssa"
program = """
g(x) = x > 0
function f(a)
    g(a) && @goto L
    print(string("one", a), begin; @label L; " two"; end, "\\n")
end
f(1)
"""
function run_child(flags)
    out = Pipe()
    p = run(pipeline(ignorestatus(`$(Base.julia_cmd()) $flags --startup-file=no -e $program`); stdout=out, stderr=devnull); wait=false)
    close(out.in)
    text = read(out, String)
    wait(p)
    return (; signal=p.termsignal, code=p.exitcode, text)
end
runs = [run_child(flags) for flags in (`--compile=yes`, `--compile=min`)]
for (mode, r) in zip(("compiled", "--compile=min"), runs)
    println(rpad(mode, 14), " signal ", r.signal, ", exit code ", r.code, ", output ", repr(r.text))
end
# A correct Julia would reject the program (exit code 1 and no signal) or define what it prints.
println(any(r -> r.signal != 0 || r.code > 128, runs) ? "REPRODUCED $id" : "NOT REPRODUCED $id")
