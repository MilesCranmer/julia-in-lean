# Reproducer for printf-string-alternate-zero-precision-oob
# Printf %#s with precision 0 (e.g. "%#.0s", "%#1.0s", "%#.*s" with prec=0)
# crashes with BoundsError on String and Symbol arguments because plength
# omits the alternate-form quote/colon when precision >= 0, while fmt writes
# the opening '"' or ':' unconditionally even when precision == 0.

using Printf

function show_call(label, f)
    try
        r = f()
        println(label, " => ", repr(r))
        return (:ok, r)
    catch e
        println(label, " => ", typeof(e), ": ", sprint(showerror, e))
        return (:err, e)
    end
end

bad = true
for (label, f) in [
    ("@sprintf(\"%#.0s\", \"abc\")",    () -> @sprintf("%#.0s", "abc")),
    ("@sprintf(\"%#.0s\", \"\")",       () -> @sprintf("%#.0s", "")),
    ("@sprintf(\"%#.0s\", :foo)",       () -> @sprintf("%#.0s", :foo)),
    ("@sprintf(\"%#1.0s\", \"abc\")",   () -> @sprintf("%#1.0s", "abc")),
    ("@sprintf(\"%#.*s\", 0, \"abc\")", () -> @sprintf("%#.*s", 0, "abc")),
]
    k, e = show_call(label, f)
    global bad &= (k === :err && e isa BoundsError)
end

# Multi-byte UTF-8 does not throw BoundsError only because sizeof(s) - textwidth(s) >= 1,
# so instead it silently returns an unclosed quote of width 1, exceeding precision 0:
k_utf8, r_utf8 = show_call("@sprintf(\"%#.0s\", \"α\")", () -> @sprintf("%#.0s", "α"))
bad &= (k_utf8 === :ok && r_utf8 == "\"")

# Control: without '#' flag, precision 0 returns "" cleanly
k_ctrl, r_ctrl = show_call("@sprintf(\"%.0s\", \"abc\")", () -> @sprintf("%.0s", "abc"))
bad &= (k_ctrl === :ok && r_ctrl == "")

bad && println("REPRODUCED printf-string-alternate-zero-precision-oob")
