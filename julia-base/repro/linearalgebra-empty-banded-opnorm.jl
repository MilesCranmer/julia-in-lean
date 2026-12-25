using LinearAlgebra

function outcome(f)
    try
        f()
    catch e
        e
    end
end

matrices = (
    Bidiagonal(Float64[], Float64[], :U),
    SymTridiagonal(Float64[], Float64[]),
    Tridiagonal(Float64[], Float64[], Float64[]),
)

println("VERSION ", VERSION)
for A in matrices, p in (1, Inf)
    result = outcome(() -> opnorm(A, p))
    reference = opnorm(Matrix(A), p)
    println(typeof(A), " p=", p, " => ", result, "; dense reference = ", reference)
    @assert result isa BoundsError
    @assert reference == 0.0
end
println("REPRODUCED linearalgebra-empty-banded-opnorm")
