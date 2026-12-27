# Reads a field of `b = ifelse(n > 0, a, S("abc"))`. Constant propagation knows that `a` is the value
# without the field, so the φ-node that SROA made for the field has no value left, and the type
# `Union{}`. The code after the `ifelse` is then deleted, also if `n > 0` is false.
# Each program runs in a child process, because the compiled code crashes.

programs = Dict(
    "nothing" => """
        struct S; b; end
        function f(found, n, x)
            a = found ? S(x) : nothing
            b = ifelse(n > 0, a, S("abc"))
            b === nothing && return "none"
            return b.b
        end
        g(n, x) = f(false, n, x)
        print(g(0, 1))""",
    "undefined field" => """
        struct S; a; b; S(a) = new(a); S(a, b) = new(a, b); end
        function f(found, n, x)
            a = found ? S(x, x) : S(x)
            b = ifelse(n > 0, a, S("abc", "abc"))
            return b.b
        end
        g(n, x) = f(false, n, x)
        print(g(0, 1))""")
expected = Dict("nothing" => "abc", "undefined field" => "abc")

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
bad > 0 && println("REPRODUCED compiler-passes-sroa-field-read-unreachable")
