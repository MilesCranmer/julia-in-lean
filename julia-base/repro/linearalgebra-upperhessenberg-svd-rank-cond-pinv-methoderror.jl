# Reproducer for linearalgebra-upperhessenberg-svd-rank-cond-pinv-methoderror
# LinearAlgebra.eigencopy_oftype(::UpperHessenberg, S) preserves the UpperHessenberg
# wrapper (hessenberg.jl:457), causing svd, svdvals, hessenberg, cond, rank, pinv,
# nullspace, and opnorm(H, 2) to throw MethodError on all UpperHessenberg matrices.

using LinearAlgebra

H = UpperHessenberg([1.0 2.0 3.0; 4.0 5.0 6.0; 0.0 7.0 8.0])
M = Matrix(H)

ops = [
    ("svd",        A -> svd(A).S),
    ("svdvals",    svdvals),
    ("hessenberg", hessenberg),
    ("cond",       cond),
    ("rank",       rank),
    ("pinv",       pinv),
    ("nullspace",  nullspace),
    ("opnorm2",    A -> opnorm(A, 2)),
]

let
    all_method_err = true
    all_dense_ok = true
    for (name, f) in ops
        err = try; f(H); nothing; catch e; e; end
        dok = try; f(M); true; catch; false; end
        println(rpad(name, 11), " UpperHessenberg => ", typeof(err), ": ", first(split(sprint(showerror, err), '\n')))
        all_method_err &= (err isa MethodError)
        all_dense_ok &= dok
    end
    println("dense Matrix(H) all 8 succeeded => ", all_dense_ok)

    if all_method_err && all_dense_ok
        println("REPRODUCED linearalgebra-upperhessenberg-svd-rank-cond-pinv-methoderror")
    else
        println("NOT REPRODUCED")
    end
end
