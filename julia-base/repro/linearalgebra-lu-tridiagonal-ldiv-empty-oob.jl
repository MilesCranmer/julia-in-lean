using LinearAlgebra

function run_sub(code::String, extra::Vector{String}=String[])
    cmd = `$(Base.julia_cmd()) --startup-file=no --history-file=no $extra -e $("using LinearAlgebra; " * code)`
    out = IOBuffer()
    err = IOBuffer()
    p = run(pipeline(ignorestatus(cmd), stdout=out, stderr=err))
    e = strip(String(take!(err)))
    first_err = isempty(e) ? "" : first(split(e, "\n"))
    return (p.exitcode, first_err)
end

F = lu(Tridiagonal(Float64[], Float64[], Float64[]))

# 1. Live silent memory corruption outside a 0x3 view under default bounds checking
Xp = [10.0 20.0 30.0; 40.0 50.0 60.0]
ldiv!(F, view(Xp, 2:1, 1:3))
println("ldiv!(F, view(X, 2:1, 1:3)) corrupted X[1, :] from [10.0, 20.0, 30.0] to ", Xp[1, :])

Xt = [10.0 20.0 30.0; 40.0 50.0 60.0]
ldiv!(transpose(F), view(Xt, 1:0, 1:3))
println("ldiv!(transpose(F), view(X, 1:0, 1:3)) corrupted X[1, :] from [10.0, 20.0, 30.0] to ", Xt[1, :])

Xa = [10.0 20.0 30.0; 40.0 50.0 60.0]
ldiv!(adjoint(F), view(Xa, 1:0, 1:3))
println("ldiv!(adjoint(F), view(X, 1:0, 1:3)) corrupted X[1, :] from [10.0, 20.0, 30.0] to ", Xa[1, :])

# 2. Deterministic BoundsError under --check-bounds=yes
c_p, e_p = run_sub("ldiv!(lu(Tridiagonal(Float64[], Float64[], Float64[])), zeros(0, 3))", ["--check-bounds=yes"])
c_t, e_t = run_sub("ldiv!(transpose(lu(Tridiagonal(Float64[], Float64[], Float64[]))), zeros(0, 3))", ["--check-bounds=yes"])
c_a, e_a = run_sub("ldiv!(adjoint(lu(Tridiagonal(Float64[], Float64[], Float64[]))), zeros(0, 3))", ["--check-bounds=yes"])
c_r, e_r = run_sub("rdiv!(zeros(3, 0), lu(Tridiagonal(Float64[], Float64[], Float64[])))", ["--check-bounds=yes"])
println("--check-bounds=yes plain    : exit=", c_p, " err=", e_p)
println("--check-bounds=yes transpose: exit=", c_t, " err=", e_t)
println("--check-bounds=yes adjoint  : exit=", c_a, " err=", e_a)
println("--check-bounds=yes rdiv!    : exit=", c_r, " err=", e_r)

@assert Xp[1, :] != [10.0, 20.0, 30.0]
@assert Xt[1, :] != [10.0, 20.0, 30.0]
@assert Xa[1, :] != [10.0, 20.0, 30.0]
@assert c_p != 0 && occursin("BoundsError", e_p)
@assert c_t != 0 && occursin("BoundsError", e_t)
@assert c_a != 0 && occursin("BoundsError", e_a)
@assert c_r != 0 && occursin("BoundsError", e_r)
println("REPRODUCED linearalgebra-lu-tridiagonal-ldiv-empty-oob")
