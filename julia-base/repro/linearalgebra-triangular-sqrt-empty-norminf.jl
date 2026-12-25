using LinearAlgebra

U0 = UpperTriangular(zeros(0, 0))
L0 = LowerTriangular(zeros(0, 0))

ok_dense = size(sqrt(zeros(0, 0))) == (0, 0)

u_err = try
    sqrt(U0)
    nothing
catch e
    e
end

l_err = try
    sqrt(L0)
    nothing
catch e
    e
end

println("sqrt(zeros(0, 0)) ok = ", ok_dense)
println("sqrt(UpperTriangular(zeros(0, 0))) => ", u_err === nothing ? "OK (0x0)" : sprint(showerror, u_err))
println("sqrt(LowerTriangular(zeros(0, 0))) => ", l_err === nothing ? "OK (0x0)" : sprint(showerror, l_err))

if ok_dense && (u_err isa ArgumentError) && (l_err isa ArgumentError)
    ok_nocheck = size(sqrt(U0; check=false)) == (0, 0)
    println("sqrt(UpperTriangular(zeros(0, 0)); check=false) ok = ", ok_nocheck)
    @assert ok_nocheck
    println("REPRODUCED linearalgebra-triangular-sqrt-empty-norminf")
else
    println("NOT_REPRODUCED linearalgebra-triangular-sqrt-empty-norminf")
end
