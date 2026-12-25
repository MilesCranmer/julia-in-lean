using LinearAlgebra

function show_err(label, f)
    try
        r = f()
        println(label, " = ", repr(r))
        return nothing
    catch e
        println(label, " = ", typeof(e), ": ", sprint(showerror, e))
        return e
    end
end

F00 = svd(zeros(0, 0))
F03 = svd(zeros(0, 3))
F30 = svd(zeros(3, 0))

e_mat00  = show_err("rank(zeros(0, 0))", () -> rank(zeros(0, 0)))
e_svd00  = show_err("rank(svd(zeros(0, 0)))", () -> rank(F00))
e_svd03  = show_err("rank(svd(zeros(0, 3)))", () -> rank(F03))
e_svd30  = show_err("rank(svd(zeros(3, 0)))", () -> rank(F30))
e_rtol   = show_err("rank(svd(zeros(0, 0)); rtol=1e-6)", () -> rank(F00; rtol=1e-6))

if applicable(nullspace, F03)
    e_ns = show_err("nullspace(svd(zeros(0, 3)))", () -> nullspace(F03))
    @assert e_ns isa BoundsError
end

@assert e_mat00 === nothing
@assert e_svd00 isa BoundsError
@assert e_svd03 isa BoundsError
@assert e_svd30 isa BoundsError
@assert e_rtol isa BoundsError
println("REPRODUCED linearalgebra-svd-empty-rank-nullspace-boundserror")
