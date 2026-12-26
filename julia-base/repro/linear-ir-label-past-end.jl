# A `try` without a normal end, whose `finally` ends in an `if` without `else`, as the last
# expression of a function. Lowering puts the label of the missing `else` after the last statement.
# Inference throws an internal BoundsError, and code generation can crash on such code (1.10).
id = "linear-ir-label-past-end"
function f(n=3, r=Ref(0))
    try
        @label again
        n -= 1
        n < 0 && error("done")
        @goto again
    finally
        if r[] == 0
            r[] += 1
        end
    end
end
ci = code_lowered(f, (Int, Base.RefValue{Int}))[1]
label(st) = st isa Core.GotoNode ? st.label : st isa Core.GotoIfNot ? st.dest : 0
last_label = maximum(label, ci.code)
println("statements: ", length(ci.code), ", last label: ", last_label)
err = try
    code_typed(f, (Int, Base.RefValue{Int}))
    nothing
catch e
    e
end
println("code_typed throws ", err === nothing ? "nothing" : typeof(err))
println(last_label == length(ci.code) + 1 && err isa BoundsError ? "REPRODUCED $id" : "NOT REPRODUCED $id")
