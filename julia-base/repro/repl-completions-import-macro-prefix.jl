using REPL

println("JULIA ", VERSION, " COMMIT ", Base.GIT_VERSION_INFO.commit)

# Completing macros (and var"...") under an explicit module prefix in `import`
cs1, r1, ok1 = REPL.REPLCompletions.completions("import Base.@s", 14)
cs2, r2, ok2 = REPL.REPLCompletions.completions("import Base.Meta.@q", 19)
cs3, r3, ok3 = REPL.REPLCompletions.completions("import Base.var\"si", 18)

# Controls: non-import qualified macro completion and plain import completion work
ctrl1, _, _ = REPL.REPLCompletions.completions("Base.@s", 7)
ctrl2, _, _ = REPL.REPLCompletions.completions("import Base.si", 14)

println("completions(\"import Base.@s\", 14)      => count=", length(cs1), " range=", r1, " ok=", ok1)
println("completions(\"import Base.Meta.@q\", 19) => count=", length(cs2), " range=", r2, " ok=", ok2)
println("completions(\"import Base.var\\\"si\", 18) => count=", length(cs3), " range=", r3, " ok=", ok3)
println("control completions(\"Base.@s\", 7)      => count=", length(ctrl1))
println("control completions(\"import Base.si\", 14) => count=", length(ctrl2))

if isempty(cs1) && isempty(cs2) && isempty(cs3) && !isempty(ctrl1) && !isempty(ctrl2)
    println("REPRODUCED repl-completions-import-macro-prefix")
end
