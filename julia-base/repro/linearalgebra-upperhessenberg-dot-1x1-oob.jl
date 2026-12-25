using LinearAlgebra

H = UpperHessenberg(fill(3.0, 1, 1))
x = [1.0]
y = [2.0]

dense_val = dot(x, Matrix(H), y)
println("dot(x, Matrix(H), y) = ", dense_val)

err = try
    dot(x, H, y)
    nothing
catch e
    e
end
println("dot(x, UpperHessenberg(fill(3.0, 1, 1)), y) = ", typeof(err), ": ", sprint(showerror, err))

H_int = UpperHessenberg(fill(3, 1, 1))
err_int = try
    dot([1], H_int, [2])
    nothing
catch e
    e
end
println("dot([1], UpperHessenberg(fill(3, 1, 1)), [2]) = ", typeof(err_int), ": ", sprint(showerror, err_int))

@assert dense_val == 6.0
@assert err isa BoundsError
@assert err_int isa BoundsError
println("REPRODUCED linearalgebra-upperhessenberg-dot-1x1-oob")
