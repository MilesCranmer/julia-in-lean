# ⊑ on the inference lattice is not transitive across slots:
# Conditional(slot 1, Any, Union{}) ⊑ Const(true) ⊑ Conditional(slot 2, Any, Union{}), but the two
# conditionals are not ⊑ each other. All three mean "always true".
const CC = Base.Compiler
# Julia 1.13 has no `ssadef` field: `Conditional(slot, thentype, elsetype)`.
mkcond(slot, t, e) = hasfield(CC.Conditional, :ssadef) ? CC.Conditional(slot, 0, t, e) : CC.Conditional(slot, t, e)
id = "compiler-tl-sqsub-transitive-cross-slot"
L = CC.typeinf_lattice(CC.NativeInterpreter())
a = mkcond(1, Any, Union{})
b = Core.Const(true)
c = mkcond(2, Any, Union{})
ab = CC.:⊑(L, a, b); bc = CC.:⊑(L, b, c); ac = CC.:⊑(L, a, c)
println("Conditional(1, 0, Any, Union{}) ⊑ Const(true) = ", ab)
println("Const(true) ⊑ Conditional(2, 0, Any, Union{}) = ", bc)
println("Conditional(1, 0, Any, Union{}) ⊑ Conditional(2, 0, Any, Union{}) = ", ac)
println(ab && bc && !ac ? "REPRODUCED $id" : "NOT REPRODUCED $id")
