using REPL

println("JULIA ", VERSION, " COMMIT ", Base.GIT_VERSION_INFO.commit)

# Bare `@` not at index 1: `completions` steps `prevind` before `@`, swallowing `.` / ` ` / `(`
cs1, r1, ok1 = REPL.REPLCompletions.completions("Base.@", 6)
cs2, r2, ok2 = REPL.REPLCompletions.completions("1 + @", 5)
cs3, r3, ok3 = REPL.REPLCompletions.completions("f(@", 3)

# Controls: leading `@` at index 1 and named `Base.@s` both return completions
ctrl1, cr1, _ = REPL.REPLCompletions.completions("@", 1)
ctrl2, cr2, _ = REPL.REPLCompletions.completions("Base.@s", 7)

println("completions(\"Base.@\", 6) => count=", length(cs1), " range=", r1, " slice=", repr("Base.@"[r1]))
println("completions(\"1 + @\", 5)  => count=", length(cs2), " range=", r2, " slice=", repr("1 + @"[r2]))
println("completions(\"f(@\", 3)    => count=", length(cs3), " range=", r3, " slice=", repr("f(@"[r3]))
println("control completions(\"@\", 1)       => count=", length(ctrl1), " range=", cr1)
println("control completions(\"Base.@s\", 7) => count=", length(ctrl2), " range=", cr2)

if isempty(cs1) && r1 == 5:6 &&
   isempty(cs2) && r2 == 4:5 &&
   isempty(cs3) && r3 == 2:3 &&
   !isempty(ctrl1) && !isempty(ctrl2)
    println("REPRODUCED repl-completions-at-macro-range")
end
