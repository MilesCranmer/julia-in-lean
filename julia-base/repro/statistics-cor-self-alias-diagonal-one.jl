using Statistics

x_nan = [NaN, 1.0, 2.0]
c_nan_same = cor(x_nan, x_nan)
c_nan_copy = cor(x_nan, copy(x_nan))
println("cor([NaN, 1.0, 2.0], same) = ", c_nan_same, " | cor(..., copy) = ", c_nan_copy)

x_const = [1.0, 1.0, 1.0]
c_const_same = cor(x_const, x_const)
c_const_copy = cor(x_const, copy(x_const))
println("cor([1.0, 1.0, 1.0], same) = ", c_const_same, " | cor(..., copy) = ", c_const_copy)

x_inf = [Inf, 1.0, 2.0]
c_inf_same = cor(x_inf, x_inf)
c_inf_copy = cor(x_inf, copy(x_inf))
println("cor([Inf, 1.0, 2.0], same) = ", c_inf_same, " | cor(..., copy) = ", c_inf_copy)

x_empty = Float64[]
c_empty_same = cor(x_empty, x_empty)
c_empty_copy_err = try
    cor(x_empty, copy(x_empty))
    nothing
catch e
    e
end
println("cor(Float64[], same) = ", c_empty_same, " | cor(..., copy) = ", typeof(c_empty_copy_err))

X_nan = [NaN 1.0; 2.0 3.0]
M_nan = cor(X_nan)
M_nan_same = cor(X_nan, X_nan)
M_nan_copy = cor(X_nan, copy(X_nan))
println("cor([NaN 1.0; 2.0 3.0]) = ", M_nan)
println("cor(X_nan, X_nan)       = ", M_nan_same)
println("cor(X_nan, copy(X_nan)) = ", M_nan_copy)

X_const = ones(3, 2)
M_const = cor(X_const)
M_const_copy = cor(X_const, copy(X_const))
println("cor(ones(3, 2))               = ", M_const)
println("cor(ones(3, 2), ones(3, 2))   = ", M_const_copy)

ok = c_nan_same === 1.0 && isnan(c_nan_copy) &&
     c_const_same === 1.0 && isnan(c_const_copy) &&
     c_inf_same === 1.0 && isnan(c_inf_copy) &&
     c_empty_same === 1.0 && c_empty_copy_err isa ArgumentError &&
     M_nan[1, 1] === 1.0 && M_nan_same[1, 1] === 1.0 && isnan(M_nan_copy[1, 1]) &&
     M_const[1, 1] === 1.0 && isnan(M_const_copy[1, 1])

println(ok ? "REPRODUCED statistics-cor-self-alias-diagonal-one" : "NOT_REPRODUCED statistics-cor-self-alias-diagonal-one")
