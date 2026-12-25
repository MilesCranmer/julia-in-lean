# Reproducer for statistics-cov-zero-variables-boundserror
# Statistics.covzm unconditionally evaluates first(C) on the 0x0 matrix C when a matrix
# has 0 variables (e.g. zeros(2, 0)), throwing BoundsError while cor(zeros(2, 0)) succeeds.

using Statistics

err_1 = try; cov(zeros(2, 0)); nothing; catch e; e; end
err_2 = try; cov(zeros(2, 0), zeros(2, 0)); nothing; catch e; e; end
err_d2 = try; cov(zeros(0, 2); dims=2); nothing; catch e; e; end
cor_ok = cor(zeros(2, 0))
var_ok = var(zeros(2, 0); dims=1)

println("cov(zeros(2, 0))                 => ", typeof(err_1), ": ", first(split(sprint(showerror, err_1), '\n')))
println("cov(zeros(2, 0), zeros(2, 0))    => ", typeof(err_2), ": ", first(split(sprint(showerror, err_2), '\n')))
println("cov(zeros(0, 2); dims=2)         => ", typeof(err_d2), ": ", first(split(sprint(showerror, err_d2), '\n')))
println("cor(zeros(2, 0))                 => ", typeof(cor_ok), " size=", size(cor_ok))
println("var(zeros(2, 0); dims=1)         => ", typeof(var_ok), " size=", size(var_ok))

if err_1 isa BoundsError && err_2 isa BoundsError && err_d2 isa BoundsError &&
   size(cor_ok) == (0, 0) && size(var_ok) == (1, 0)
    println("REPRODUCED statistics-cov-zero-variables-boundserror")
else
    println("NOT REPRODUCED")
end
