using LinearAlgebra

let
    Bu = Bidiagonal(Float64[], Float64[], :U)
    Bl = Bidiagonal(Float64[], Float64[], :L)

    ok_mul = size(Bu * zeros(0, 3)) == (0, 3) && length(Bu * Float64[]) == 0
    ok_diag = size(lmul!(Diagonal(Float64[]), zeros(0, 3))) == (0, 3)

    cases = [
        ("lmul!(Bidiagonal(:U), zeros(0, 3))", () -> lmul!(Bu, zeros(0, 3))),
        ("lmul!(Bidiagonal(:L), zeros(0, 3))", () -> lmul!(Bl, zeros(0, 3))),
        ("lmul!(Bidiagonal(:U), Float64[])",   () -> lmul!(Bu, Float64[])),
        ("lmul!(Bidiagonal(:L), Float64[])",   () -> lmul!(Bl, Float64[])),
    ]

    all_bounds = true
    for (label, f) in cases
        err = try
            f()
            nothing
        catch e
            e
        end
        println(label, " => ", err === nothing ? "OK" : sprint(showerror, err))
        all_bounds &= (err isa BoundsError)
    end

    println("Bu * zeros(0, 3) & Bu * Float64[] ok = ", ok_mul, ", lmul!(Diagonal(0x0), ...) ok = ", ok_diag)
    @assert ok_mul && ok_diag && all_bounds
    println("REPRODUCED linearalgebra-bidiagonal-lmul-empty-boundserror")
end
