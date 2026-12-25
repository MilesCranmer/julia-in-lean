function reference_rem2pi(x::BigFloat, reference_precision::Int, target_precision::Int)
    setprecision(BigFloat, reference_precision) do
        x_high = BigFloat(x)
        remainder_high = rem(x_high, 2 * BigFloat(pi), RoundNearest)
        setprecision(BigFloat, target_precision) do
            BigFloat(remainder_high)
        end
    end
end

setprecision(BigFloat, 256) do
    x = BigFloat("1e100")
    got = rem2pi(x, RoundNearest)
    expected = reference_rem2pi(x, 1024, precision(x))
    higher_precision_check = reference_rem2pi(x, 2048, precision(x))
    control = rem2pi(BigFloat(1), RoundNearest)

    println("rem2pi(BigFloat(1e100), RoundNearest) = ", repr(got))
    println("1024-bit pi reference = ", repr(expected))
    println("absolute error = ", repr(abs(got - expected)))
    println("control rem2pi(BigFloat(1), RoundNearest) = ", repr(control))

    @assert expected == higher_precision_check
    @assert abs(got - expected) > BigFloat("0.1")
    @assert control == 1

    println("REPRODUCED mathfuncs-bigfloat-rem2pi-rounded-pi")
end
