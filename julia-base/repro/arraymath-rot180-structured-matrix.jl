using LinearAlgebra

U = UpperTriangular([1 2; 0 3])
S = Symmetric([1 2; 2 3])
B = Bidiagonal([1, 2], [3], :U)

println("rotl90(U)         = ", repr(rotl90(U)))
println("rotl90(rotl90(U)) = ", repr(rotl90(rotl90(U))))
println("rot180(Matrix(U)) = ", repr(rot180(Matrix(U))))

err_u = try rot180(U); nothing catch e; e end
err_u2 = try rotl90(U, 2); nothing catch e; e end
err_s = try rot180(S); nothing catch e; e end
err_b = try rot180(B); nothing catch e; e end

println("rot180(U)         = ", typeof(err_u), ": ", sprint(showerror, err_u))
println("rotl90(U, 2)      = ", typeof(err_u2), ": ", sprint(showerror, err_u2))
println("rot180(S)         = ", typeof(err_s), ": ", sprint(showerror, err_s))
println("rot180(B)         = ", typeof(err_b), ": ", sprint(showerror, err_b))

if err_u isa ArgumentError && err_u2 isa ArgumentError &&
        err_s isa ArgumentError && err_b isa ArgumentError &&
        rotl90(rotl90(U)) == [3 0; 2 1] && rot180(Matrix(U)) == [3 0; 2 1]
    println("REPRODUCED arraymath-rot180-structured-matrix")
end
