# Only one endpoint is read; no full collection or external package is needed.
id = "gaps-small-rational-rounded-f16"
matched = try
    r = range(Float16(0.1); step=Float16(0.3), length=3419)
    q = big(10255) // big(10)
    expected = setprecision(BigFloat, 256) do
        Float16(BigFloat(numerator(q)) / BigFloat(denominator(q)))
    end
    actual = r[3419]
    println("actual = ", actual, ", correctly rounded 1025.5 = ", expected)
    length(r) == 3419 && r.ref == 0.1 && r.step == 0.3 && r.offset == 1 &&
        reinterpret(UInt16, actual) == 0x6401 && reinterpret(UInt16, expected) == 0x6402
catch err
    println("unexpected exception: ", typeof(err))
    false
end
println((matched ? "REPRODUCED " : "NOT_REPRODUCED ") * id)
