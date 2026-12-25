# All inputs and outputs are finite; the positive endpoint is one subnormal unit.
id = "gaps-f64-both-endpoints"
matched = try
    endpoint = nextfloat(0.0)
    r = range(0.0; stop=endpoint, length=3)
    println("supplied stop = ", endpoint, ", values = ", collect(r))
    isfinite(endpoint) && reinterpret(UInt64, endpoint) == 1 &&
        length(r) == 3 && collect(r) == [0.0, 0.0, 0.0] && last(r) != endpoint
catch err
    println("unexpected exception: ", typeof(err))
    false
end
println((matched ? "REPRODUCED " : "NOT_REPRODUCED ") * id)
