using LinearAlgebra

U0 = UnitUpperTriangular(zeros(0, 0))
L0 = UnitLowerTriangular(zeros(0, 0))

dense_res = sqrt(Matrix(U0))
println("sqrt(Matrix(U0)) = ", repr(dense_res), " size=", size(dense_res))

err_u = try sqrt(U0); nothing catch e; e end
err_l = try sqrt(L0); nothing catch e; e end

println("sqrt(UnitUpperTriangular(zeros(0, 0))) = ", typeof(err_u), ": ", sprint(showerror, err_u))
println("sqrt(UnitLowerTriangular(zeros(0, 0))) = ", typeof(err_l), ": ", sprint(showerror, err_l))

if size(dense_res) == (0, 0) && err_u isa BoundsError && err_l isa BoundsError
    println("REPRODUCED linearalgebra-unit-triangular-empty-sqrt")
end
