# Pinned source: Julia f755f49a9e41380d7da126b3c1db9fe7f83dd027.
# The large range is indexed lazily; nothing is collected or allocated at its length.
function check_counterexample()
    r = LinRange{Float16}(0.0, 1.0, 1000)
    x = r[end]
    member = x in r
    candidate = round(Integer, (x-first(r))/step(r)) + 1
    println("Julia ", VERSION, ": length = ", length(r), ", last indexed = ", repr(x),
            ", step = ", repr(step(r)), ", membership candidate = ", candidate,
            ", indexed value in range = ", member)
    return length(r) == 1000 && reinterpret(UInt16, x) == 0x3c00 &&
           reinterpret(UInt16, step(r)) == 0x141a &&
           candidate == 999 && x == last(r) && member == false
end
matched = try
    check_counterexample()
catch err
    println("observation: ", sprint(showerror, err))
    false
end
println((matched ? "REPRODUCED " : "NOT_REPRODUCED ") * "gaps-lin-membership-f16")
