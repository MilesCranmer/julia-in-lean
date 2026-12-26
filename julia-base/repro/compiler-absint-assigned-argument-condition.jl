# A callee that assigns its argument slot gives its caller a refinement with the new value.
# `bool_rt_to_conditional` reads the type of the slot at the return, but does not check that the
# slot still holds the argument (Compiler/src/abstractinterpretation.jl:4583-4603).
# Lowering never assigns an argument slot, so this needs a generator that returns a `CodeInfo`.
id = "compiler-absint-assigned-argument-condition"
const R = Ref(true)
template(x) = (y = x; return R[]::Bool)
const CI = copy(code_lowered(template, (Any,))[1])
for i in eachindex(CI.code)
    e = CI.code[i]
    if e isa Expr && e.head === :(=) && e.args[1] === Core.SlotNumber(3)
        CI.code[i] = Expr(:(=), Core.SlotNumber(2), 1)      # x = 1
    end
end
generator(world::UInt, source, self, x) = copy(CI)
@eval function callee(x)
    $(Expr(:meta, :generated, generator))
    $(Expr(:meta, :generated_only))
end
f(x) = callee(x) ? x + 10 : 0
r = f(3)
println("f(3) = ", r, "   (expected 13)")
println(r != 13 ? "REPRODUCED $id" : "NOT REPRODUCED $id")
