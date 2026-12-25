# Search must agree with the sorted two-element value sequence.
id = "gaps-sort-srl-f16"
matched = try
    r = range(Float16(1000); step=Float16(0.3), length=2)
    x = last(r)
    values = collect(r)
    expected = searchsortedfirst(values, x)
    actual = try
        searchsortedfirst(r, x)
    catch err
        err
    end
    println("values = ", values, ", vector answer = ", expected,
        ", range answer type = ", typeof(actual))
    length(r) == 2 && issorted(values) && expected == 2 && actual isa BoundsError
catch err
    println("unexpected exception: ", typeof(err))
    false
end
println((matched ? "REPRODUCED " : "NOT_REPRODUCED ") * id)
