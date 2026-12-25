using LinearAlgebra, SparseArrays

x = sparsevec([1], Union{Float64, Missing}[missing], 3)
d = Vector(x)
S = sparse([1], [1], Union{Float64, Missing}[missing], 3, 1)

println("norm(Vector(x), -Inf) = ", repr(norm(d, -Inf)))
println("norm(SparseMatrixCSC, -Inf) = ", repr(norm(S, -Inf)))

errs = Any[]
for p in (-Inf, -2, -1)
    try
        r = norm(x, p)
        println("norm(x, ", p, ") = ", repr(r))
    catch e
        println("norm(x, ", p, ") = ", typeof(e), ": ", sprint(showerror, e))
        push!(errs, e)
    end
end

@assert ismissing(norm(d, -Inf))
@assert ismissing(norm(S, -Inf))
if !isempty(errs)
    @assert all(e -> e isa TypeError, errs)
    println("REPRODUCED sparsearrays-sparsevector-missing-norm-neginf-typeerror")
else
    println("NOT_REPRODUCED sparsearrays-sparsevector-missing-norm-neginf-typeerror")
end
