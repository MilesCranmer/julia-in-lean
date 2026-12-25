using LinearAlgebra

function run_sub(code::String, extra::Vector{String}=String[])
    cmd = `$(Base.julia_cmd()) --startup-file=no --history-file=no $extra -e $("using LinearAlgebra; " * code)`
    out = IOBuffer()
    err = IOBuffer()
    p = run(pipeline(ignorestatus(cmd), stdout=out, stderr=err))
    e = strip(String(take!(err)))
    first_err = isempty(e) ? "" : first(split(e, "\n"))
    return (p.exitcode, p.termsignal, first_err)
end

# 1. Live silent memory corruption outside a 3x0 view under default bounds checking
X_u = [10.0 20.0; 30.0 40.0; 50.0 60.0]
V_u = view(X_u, 1:3, 1:0)
rdiv!(V_u, Bidiagonal(Float64[], Float64[], :U))
println("rdiv!(view(X, 1:3, 1:0), Bidiagonal(:U)) corrupted X[:, 1] from [10.0, 30.0, 50.0] to ", X_u[:, 1])

X_l = [10.0 20.0; 30.0 40.0; 50.0 60.0]
V_l = view(X_l, 1:3, 2:1)
rdiv!(V_l, Bidiagonal(Float64[], Float64[], :L))
println("rdiv!(view(X, 1:3, 2:1), Bidiagonal(:L)) corrupted X[:, 1] from [10.0, 30.0, 50.0] to ", X_l[:, 1])

# 2. Deterministic BoundsError under --check-bounds=yes on 3x0 / 0x0 and rdiv!
c_u, _, e_u = run_sub("rdiv!(zeros(3, 0), Bidiagonal(Float64[], Float64[], :U))", ["--check-bounds=yes"])
c_l, _, e_l = run_sub("rdiv!(zeros(3, 0), Bidiagonal(Float64[], Float64[], :L))", ["--check-bounds=yes"])
c_div, _, e_div = run_sub("zeros(3, 0) / Bidiagonal(Float64[], Float64[], :U)", ["--check-bounds=yes"])
println("--check-bounds=yes rdiv!(:U): exit=", c_u, " err=", e_u)
println("--check-bounds=yes rdiv!(:L): exit=", c_l, " err=", e_l)
println("--check-bounds=yes / (:U)   : exit=", c_div, " err=", e_div)

@assert X_u[:, 1] != [10.0, 30.0, 50.0]
@assert X_l[:, 1] != [10.0, 30.0, 50.0]
@assert c_u != 0 && occursin("BoundsError", e_u)
@assert c_l != 0 && occursin("BoundsError", e_l)
@assert c_div != 0 && occursin("BoundsError", e_div)
println("REPRODUCED linearalgebra-bidiagonal-rdiv-empty-oob")
