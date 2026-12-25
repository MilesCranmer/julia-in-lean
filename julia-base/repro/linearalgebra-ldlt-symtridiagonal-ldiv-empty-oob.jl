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
ldiv!(SymTridiagonal(Float64[], Float64[]), V)
println("ldiv!(SymTridiagonal(0x0), view(X, 2:1, 1:3)) corrupted X[1, :] from [10.0, 20.0, 30.0] to ", X[1, :])

Xr = [10.0 20.0; 30.0 40.0; 50.0 60.0]
Vr = view(Xr, 1:3, 2:1) # valid 3x0 view
rdiv!(Vr, SymTridiagonal(Float64[], Float64[]))
println("rdiv!(view(X, 1:3, 2:1), SymTridiagonal(0x0)) corrupted X[:, 1] from [10.0, 30.0, 50.0] to ", Xr[:, 1])

# 2. Deterministic BoundsError under --check-bounds=yes
c_ldiv, e_ldiv = run_sub("ldiv!(SymTridiagonal(Float64[], Float64[]), zeros(0, 3))", ["--check-bounds=yes"])
c_bs, e_bs = run_sub("SymTridiagonal(Float64[], Float64[]) \\ zeros(0, 3)", ["--check-bounds=yes"])
c_ldlt, e_ldlt = run_sub("ldiv!(ldlt(SymTridiagonal(Float64[], Float64[])), zeros(0, 3))", ["--check-bounds=yes"])
c_rdiv, e_rdiv = run_sub("rdiv!(zeros(3, 0), SymTridiagonal(Float64[], Float64[]))", ["--check-bounds=yes"])
println("--check-bounds=yes ldiv!(SymTri): exit=", c_ldiv, " err=", e_ldiv)
println("--check-bounds=yes SymTri \\ mat : exit=", c_bs, " err=", e_bs)
println("--check-bounds=yes ldiv!(ldlt)  : exit=", c_ldlt, " err=", e_ldlt)
println("--check-bounds=yes rdiv!(SymTri): exit=", c_rdiv, " err=", e_rdiv)

@assert X[1, :] != [10.0, 20.0, 30.0]
@assert Xr[:, 1] != [10.0, 30.0, 50.0]
@assert c_ldiv != 0 && occursin("BoundsError", e_ldiv)
@assert c_bs != 0 && occursin("BoundsError", e_bs)
@assert c_ldlt != 0 && occursin("BoundsError", e_ldlt)
@assert c_rdiv != 0 && occursin("BoundsError", e_rdiv)
println("REPRODUCED linearalgebra-ldlt-symtridiagonal-ldiv-empty-oob")
