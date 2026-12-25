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

# 1. Live silent memory corruption outside a 0x3 view under default bounds checking
X = [10.0 20.0 30.0; 40.0 50.0 60.0]
V = view(X, 2:1, 1:3) # valid 0x3 view
ldiv!(Tridiagonal(Float64[], Float64[], Float64[]), V)
println("ldiv!(Tridiagonal(0x0), view(X, 2:1, 1:3)) corrupted X[1, :] from [10.0, 20.0, 30.0] to ", X[1, :])

# 2. Deterministic BoundsError under --check-bounds=yes on 0x0 \ 0x3 and 0x0 \ 0-vec
c_mat, e_mat = run_sub("ldiv!(Tridiagonal(Float64[], Float64[], Float64[]), zeros(0, 3))", ["--check-bounds=yes"])
c_vec, e_vec = run_sub("ldiv!(Tridiagonal(Float64[], Float64[], Float64[]), Float64[])", ["--check-bounds=yes"])
println("--check-bounds=yes 0x3  : exit=", c_mat, " err=", e_mat)
println("--check-bounds=yes 0-vec: exit=", c_vec, " err=", e_vec)

@assert X[1, :] != [10.0, 20.0, 30.0]
@assert c_mat != 0 && occursin("BoundsError", e_mat)
@assert c_vec != 0 && occursin("BoundsError", e_vec)
println("REPRODUCED linearalgebra-tridiagonal-ldiv-empty-oob")
