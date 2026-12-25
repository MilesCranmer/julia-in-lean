# Reproducer for linearalgebra-diagonal-empty-tridiagonal-lu
# stdlib/LinearAlgebra/src/special.jl:8-11 & 50 allocate off-diagonal vectors of length
# length(A.diag) - 1 == -1 on 0x0 Diagonal matrices, throwing ArgumentError from GenericMemory.

using LinearAlgebra

D0 = Diagonal(Float64[])

cases = [
    ("lu(D0)",             () -> lu(D0)),
    ("Tridiagonal(D0)",    () -> Tridiagonal(D0)),
    ("SymTridiagonal(D0)", () -> SymTridiagonal(D0)),
    ("Bidiagonal(D0)",     () -> Bidiagonal(D0)),
]

let
    all_neg_alloc = true
    for (name, f) in cases
        err = try; f(); nothing; catch e; e; end
        msg = err === nothing ? "OK" : first(split(sprint(showerror, err), '\n'))
        println(rpad(name, 20), " => ", typeof(err), ": ", msg)
        all_neg_alloc &= (err isa ArgumentError && occursin("GenericMemory", msg))
    end

    lu_bang_ok = size(lu!(Diagonal(Float64[]))) == (0, 0)
    lu_dense_ok = size(lu(zeros(0, 0))) == (0, 0)
    bidiag2_ok = size(Bidiagonal(D0, :U)) == (0, 0)
    println("lu!(D0) ok = ", lu_bang_ok, ", lu(zeros(0,0)) ok = ", lu_dense_ok, ", Bidiagonal(D0, :U) ok = ", bidiag2_ok)

    if all_neg_alloc && lu_bang_ok && lu_dense_ok && bidiag2_ok
        println("REPRODUCED linearalgebra-diagonal-empty-tridiagonal-lu")
    else
        println("NOT REPRODUCED")
    end
end
