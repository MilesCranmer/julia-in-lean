using LinearAlgebra

function show_err(label, f)
    try
        r = f()
        println(label, " = OK (", typeof(r), ")")
        return nothing
    catch e
        println(label, " = ", typeof(e), ": ", sprint(showerror, e))
        return e
    end
end

e_ut   = show_err("eigen(UpperTriangular(zeros(0, 0)))", () -> eigen(UpperTriangular(zeros(0, 0))))
e_utv  = show_err("eigvecs(UpperTriangular(zeros(0, 0)))", () -> eigvecs(UpperTriangular(zeros(0, 0))))
e_lt   = show_err("eigen(LowerTriangular(zeros(0, 0)))", () -> eigen(LowerTriangular(zeros(0, 0))))
e_uut  = show_err("eigen(UnitUpperTriangular(zeros(0, 0)))", () -> eigen(UnitUpperTriangular(zeros(0, 0))))
e_utc  = show_err("eigen(UpperTriangular(zeros(ComplexF64, 0, 0)))", () -> eigen(UpperTriangular(zeros(ComplexF64, 0, 0))))
e_val  = show_err("eigvals(UpperTriangular(zeros(0, 0)))", () -> eigvals(UpperTriangular(zeros(0, 0))))
e_dens = show_err("eigen(zeros(0, 0))", () -> eigen(zeros(0, 0)))

@assert e_ut isa ArgumentError
@assert e_utv isa ArgumentError
@assert e_lt isa ArgumentError
@assert e_uut isa ArgumentError
@assert e_utc isa ArgumentError
@assert e_val === nothing
@assert e_dens === nothing
println("REPRODUCED linearalgebra-triangular-empty-eigen-trevc-lapack-error")
