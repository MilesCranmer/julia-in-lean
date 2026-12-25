# Search must agree with the sorted two-element value sequence.
id = "gaps-sort-srl-f32"
matched = try
    r = range(1.0f7; step=0.6f0, length=2)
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
