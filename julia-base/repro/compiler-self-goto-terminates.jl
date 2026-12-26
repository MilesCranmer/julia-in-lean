# A `goto` to its own statement is not counted as a backedge, so an endless loop is inferred to
# terminate (handle_control_backedge!, Compiler/src/abstractinterpretation.jl:4654). The branch into
# the loop is then removed. The call runs only when the effect is wrong, as it would never end otherwise.
id = "compiler-self-goto-terminates"
f(c) = (c && return 1; @label L; @goto L)
eff = Base.infer_effects(f, (Bool,))
println("infer_effects(f, (Bool,)) = ", eff)
wrong = Base.Compiler.is_terminates(eff)
wrong && println("f(false) = ", f(false))
println(wrong ? "REPRODUCED $id" : "NOT REPRODUCED $id")
