values = (
    complex(1.0, Inf),
    complex(1.0, -Inf),
    complex(1.0, NaN),
    complex(Inf, Inf),
)
for z in values
    text = repr(z)
    parsed = tryparse(ComplexF64, text)
    without_star = replace(text, "*im" => "im")
    control = tryparse(ComplexF64, without_star)
    println(repr(z), " -> ", repr(text), " -> ", repr(parsed),
            "; without * -> ", repr(control))
    @assert parsed === nothing
    @assert control !== nothing
end
finite = complex(1.0, 2.0)
@assert tryparse(ComplexF64, repr(finite)) == finite
println("REPRODUCED parseprint-complex-nonfinite-roundtrip")
