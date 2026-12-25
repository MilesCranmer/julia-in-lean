# The source promises first/last endpoint preservation even for length zero.
id = "gaps-small-short-endpoints-f32"
matched = try
    a, b = 1.0f0, 1.0f-20
    r = range(a; stop=b, length=0)
    println("first = ", first(r), ", last = ", last(r), ", supplied stop = ", b)
    small_stop_bug =
        length(r) == 0 && first(r) == a && last(r) == 0.0f0 && b != 0.0f0

    reasonable_a = Float32(2)^60
    reasonable_b = 1.0f0
    reasonable_r = range(reasonable_a; stop=reasonable_b, length=0)
    control = range(4.0f0; stop=1.0f0, length=0)
    println("typeof(r): ", typeof(reasonable_r))
    println("first(r): ", first(reasonable_r))
    println("last(r): ", last(reasonable_r))
    println("first(r) == a: ", first(reasonable_r) == reasonable_a)
    println("last(r) == b: ", last(reasonable_r) == reasonable_b)
    println("control range(4f0; stop=1f0, length=0) (first, last): ",
            (first(control), last(control)))
    reasonable_bug =
        length(reasonable_r) == 0 &&
        first(reasonable_r) == reasonable_a &&
        last(reasonable_r) == 0.0f0 &&
        last(reasonable_r) != reasonable_b &&
        (first(control), last(control)) == (4.0f0, 1.0f0)

    small_stop_bug && reasonable_bug
catch err
    println("unexpected exception: ", typeof(err))
    false
end
println((matched ? "REPRODUCED " : "NOT_REPRODUCED ") * id)
