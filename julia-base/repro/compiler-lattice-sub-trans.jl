const CC = isdefined(Base, :Compiler) ? Base.Compiler : Core.Compiler
const id = "compiler-lattice-sub-trans"

function conditional(isdefined)
    if applicable(CC.Conditional, 1, 1, Any, Union{})
        return CC.Conditional(1, 1, Any, Union{}; isdefined)
    end
    return CC.Conditional(1, Any, Union{}; isdefined)
end

a = conditional(false)
b = CC.Const(true)
c = conditional(true)
sub = getfield(CC, Symbol("⊑"))
results = (sub(a, b), sub(b, c), sub(a, c))

println("a = ", a)
println("b = ", b)
println("c = ", c)
println("a ⊑ b = ", results[1])
println("b ⊑ c = ", results[2])
println("a ⊑ c = ", results[3])
println(results == (true, true, false) ? "REPRODUCED $id" : "NOT_REPRODUCED $id")
