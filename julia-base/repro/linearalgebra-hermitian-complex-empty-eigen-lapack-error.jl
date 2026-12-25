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

H0 = Hermitian(zeros(ComplexF64, 0, 0))
H0_32 = Hermitian(zeros(ComplexF32, 0, 0))

e_eig   = show_err("eigen(Hermitian(zeros(ComplexF64, 0, 0)))", () -> eigen(H0))
e_vecs  = show_err("eigvecs(Hermitian(zeros(ComplexF64, 0, 0)))", () -> eigvecs(H0))
e_exp   = show_err("exp(Hermitian(zeros(ComplexF64, 0, 0)))", () -> exp(H0))
e_sqrt  = show_err("sqrt(Hermitian(zeros(ComplexF64, 0, 0)))", () -> sqrt(H0))
e_eig32 = show_err("eigen(Hermitian(zeros(ComplexF32, 0, 0)))", () -> eigen(H0_32))
e_syev  = show_err("LAPACK.syev!('V', 'U', zeros(ComplexF64, 0, 0))", () -> LAPACK.syev!('V', 'U', zeros(ComplexF64, 0, 0)))
e_syevd = show_err("LAPACK.syevd!('V', 'U', zeros(ComplexF64, 0, 0))", () -> LAPACK.syevd!('V', 'U', zeros(ComplexF64, 0, 0)))
e_dense = show_err("eigen(zeros(ComplexF64, 0, 0))", () -> eigen(zeros(ComplexF64, 0, 0)))
e_sym   = show_err("eigen(Symmetric(zeros(0, 0)))", () -> eigen(Symmetric(zeros(0, 0))))

@assert e_eig isa ArgumentError
@assert e_vecs isa ArgumentError
@assert e_exp isa ArgumentError
@assert e_sqrt isa ArgumentError
@assert e_eig32 isa ArgumentError
@assert e_syev isa ArgumentError
@assert e_syevd isa ArgumentError
@assert e_dense === nothing
@assert e_sym === nothing
println("REPRODUCED linearalgebra-hermitian-complex-empty-eigen-lapack-error")
