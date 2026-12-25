using LinearAlgebra

dense_res = logabsdet(zeros(0, 0))
println("logabsdet(zeros(0, 0))                         = ", repr(dense_res))

err_d = try logabsdet(Diagonal(Float64[])); nothing catch e; e end
err_s = try logabsdet(Symmetric(zeros(0, 0))); nothing catch e; e end
err_h = try logabsdet(Hermitian(zeros(0, 0))); nothing catch e; e end
err_t = try logabsdet(SymTridiagonal(Float64[], Float64[])); nothing catch e; e end

println("logabsdet(Diagonal(Float64[]))                 = ", typeof(err_d), ": ", sprint(showerror, err_d))
println("logabsdet(Symmetric(zeros(0, 0)))              = ", typeof(err_s), ": ", sprint(showerror, err_s))
println("logabsdet(Hermitian(zeros(0, 0)))              = ", typeof(err_h), ": ", sprint(showerror, err_h))
println("logabsdet(SymTridiagonal(Float64[], Float64[])) = ", typeof(err_t), ": ", sprint(showerror, err_t))

if dense_res == (0.0, 1.0) && err_d isa ArgumentError && err_s isa ArgumentError &&
        err_h isa ArgumentError && err_t isa ArgumentError
    println("REPRODUCED linearalgebra-empty-logabsdet")
end
