# The slot 1 of an opaque closure holds the captured variables, not the closure. A condition on it
# that the callee returns is attached to the slot that holds the closure in the caller
# (abstract_call_unknown and from_interconditional,
# Compiler/src/abstractinterpretation.jl:3249-3254,501-590).
id = "compiler-absint-opaque-closure-self"
function f(v)
    x = Base.inferencebarrier(v)
    oc = Base.Experimental.@opaque () -> x isa Int
    return Core.ifelse(oc(), oc, nothing)
end
rt = Base.infer_return_type(f, (Any,))
r = f(1)
println("infer_return_type(f, (Any,)) = ", rt)
println("f(1) === nothing: ", r === nothing, "   (expected false)")
println(rt === Nothing && r === nothing ? "REPRODUCED $id" : "NOT REPRODUCED $id")
