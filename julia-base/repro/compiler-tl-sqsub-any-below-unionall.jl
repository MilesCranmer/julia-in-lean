# Any <: T holds for T = Union{Int, S} where S, but Any ⊑ T is false on the inference lattice:
# the conditional layer answers false for `a === Any` before it asks subtyping.
const CC = Base.Compiler
id = "compiler-tl-sqsub-any-below-unionall"
L = CC.typeinf_lattice(CC.NativeInterpreter())
OL = CC.optimizer_lattice(CC.NativeInterpreter())
T = Union{Int, S} where S
sub = Any <: T
r = CC.:⊑(L, Any, T)
println("Any <: T = ", sub, ", T <: Any = ", T <: Any)
println("typeinf: Any ⊑ T = ", r)
println("optimizer: Any ⊑ T = ", CC.:⊑(OL, Any, T))
println(sub && !r ? "REPRODUCED $id" : "NOT REPRODUCED $id")
