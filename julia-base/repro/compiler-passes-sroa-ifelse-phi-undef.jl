# Reads a field of `b = ifelse(c, a, ...)`, where `a` can be `nothing`. SROA replaces the read by a
# `Core.ifelse` of a φ-node that has no value if `a` is `nothing`. `Core.ifelse` evaluates it anyway.
# Each program runs in a child process, because the compiled code can crash.

programs = Dict(
    "segfault" => """
        struct S; a; b; end
        function f(c, d, a, b)
            x = d ? nothing : S(a, b)
            y = Core.ifelse(c, x, S(a, nothing))
            return y === nothing ? "none" : y.b
        end
        print(f(true, true, 1, "x"))""",
    "unreachable" => """
        struct S; b; end
        function f(found, n, x)
            a = found ? S(x) : nothing
            b = ifelse(n > 0, a, S("abc"))
            b === nothing && return "none"
            return b.b
        end
        g(n, x) = f(false, n, x)
        print(g(0, 1))""")
expected = Dict("segfault" => "none", "unreachable" => "abc")

println("JULIA ", VERSION, " ", Base.GIT_VERSION_INFO.commit)
bad = 0
for k in sort!(collect(keys(programs)))
    out = IOBuffer()
    p = run(pipeline(ignorestatus(`$(Base.julia_cmd()) --startup-file=no -e $(programs[k])`); stdout=out, stderr=devnull))
    got = String(take!(out))
    ok = success(p) && got == expected[k]
    println(k, ": ", ok ? "ok" : "exit code $(p.exitcode), signal $(p.termsignal), output $(repr(got))")
    ok || (global bad += 1)
end
bad > 0 && println("REPRODUCED compiler-passes-sroa-ifelse-phi-undef")
