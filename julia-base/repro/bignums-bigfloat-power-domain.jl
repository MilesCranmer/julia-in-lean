function outcome(f)
    try
        return repr(f())
    catch e
        return "throws " * string(typeof(e))
    end
end

float_result = outcome(() -> (-1.0)^0.5)
big_result = outcome(() -> big"-1.0"^big"0.5")
big_integer_base = outcome(() -> big(-1)^big"0.5")
complex_control = Complex(big"-1.0")^big"0.5"

println("(-1.0)^0.5 -> ", float_result)
println("BigFloat(-1)^BigFloat(0.5) -> ", big_result)
println("BigInt(-1)^BigFloat(0.5) -> ", big_integer_base)
println("Complex{BigFloat} control -> ", repr(complex_control))

@assert float_result == "throws DomainError"
@assert big_result == "NaN" && big_integer_base == "NaN"
@assert complex_control == complex(big"0.0", big"1.0")
println("REPRODUCED bignums-bigfloat-power-domain")
