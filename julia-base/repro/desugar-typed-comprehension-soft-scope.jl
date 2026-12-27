# In the REPL, an assignment in a typed comprehension changes a global variable.
using REPL
repl(code) = Core.eval(Main, REPL.softscope(Meta.parseall(code)))
repl("s = 0")
repl("[(s = i) for i in 1:3]")
untyped = repl("s")
repl("s = 0")
repl("Int[(s = i) for i in 1:3]")
typed = repl("s")
println("s after [(s = i) for i in 1:3]: ", untyped)
println("s after Int[(s = i) for i in 1:3]: ", typed)
typed == 0 || println("REPRODUCED desugar-typed-comprehension-soft-scope")
