# Lazy range: no allocation proportional to its length.
id = "gaps-small-rational-rounded-f32"
matched = try
    r = range(Float32(1/3); step=Float32(1/3), length=50331657)
    actual = r[end]
    expected = Float32(16777219)
    println("actual = ", actual, ", correctly rounded 16777219 = ", expected)
    r.ref == 1/3 && r.step == 1/3 && r.offset == 1 &&
        reinterpret(UInt32, actual) == 0x4b800001 &&
        reinterpret(UInt32, expected) == 0x4b800002
catch err
    println("unexpected exception: ", typeof(err))
    false
end
println((matched ? "REPRODUCED " : "NOT_REPRODUCED ") * id)
