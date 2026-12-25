# Reproducer for statistics-cov-empty-observations-negzero
# Statistics.covzm divides unscaled_covzm (+0.0) by (n - corrected) == -1 for n == 0
# and corrected == true, returning finite -0.0 instead of NaN.

using Statistics

c_vec = cov(Float64[])
c_vec_uncorr = cov(Float64[]; corrected=false)
v_vec = var(Float64[])

c_mat = cov(zeros(0, 2))
c_mat_uncorr = cov(zeros(0, 2); corrected=false)
c_mat_1 = cov(zeros(1, 2))
v_mat = var(zeros(0, 2); dims=1)

println("cov(Float64[])                     => ", repr(c_vec))
println("cov(Float64[]; corrected=false)    => ", repr(c_vec_uncorr))
println("var(Float64[])                     => ", repr(v_vec))
println("cov(zeros(0, 2))                   => ", repr(c_mat))
println("cov(zeros(0, 2); corrected=false)  => ", repr(c_mat_uncorr))
println("cov(zeros(1, 2))                   => ", repr(c_mat_1))
println("var(zeros(0, 2); dims=1)           => ", repr(v_mat))

if c_vec === -0.0 && isnan(c_vec_uncorr) && isnan(v_vec) &&
   all(x -> x === -0.0, c_mat) && all(isnan, c_mat_uncorr) &&
   all(isnan, c_mat_1) && all(isnan, v_mat)
    println("REPRODUCED statistics-cov-empty-observations-negzero")
else
    println("NOT REPRODUCED")
end
