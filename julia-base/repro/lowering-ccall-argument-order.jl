# `ccall` evaluates the arguments of type `Any` after all others.
getfield0(v) = ccall(:jl_get_nth_field, Any, (Any, Csize_t), popfirst!(v), popfirst!(v))
macrocall(v) = @ccall jl_get_nth_field(popfirst!(v)::Any, popfirst!(v)::Csize_t)::Any
val(f) = try f() catch e; typeof(e) end
r1 = val(() -> getfield0(Any[(10, 20, 30), 1]))
r2 = val(() -> macrocall(Any[(10, 20, 30), 1]))
order = Int[]
lg(n, x) = (push!(order, n); x)
ccall(:jl_get_nth_field, Any, (Any, Csize_t), lg(1, (10, 20, 30)), lg(2, 1))
println("popfirst! twice: ", r1, ", ", r2)
println("order of evaluation: ", order)
order == [2, 1] && r1 === MethodError && println("REPRODUCED lowering-ccall-argument-order")
