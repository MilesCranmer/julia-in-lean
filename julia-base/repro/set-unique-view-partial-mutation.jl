function main()
    reproduced = true
    for (label, f!) in (("unique!(identity, v)", v -> unique!(identity, v)),
                        ("unique!(v)", v -> unique!(v)))
        parent = [1, 1, 2]
        v = view(parent, :)
        result = try
            f!(v)
        catch err
            err
        end
        outcome = result isa Exception ? nameof(typeof(result)) : repr(result)
        println(label, ": ", outcome, "; parent = ", parent)
        reproduced &= result isa MethodError && parent == [1, 2, 2]
    end
    reproduced && println("REPRODUCED set-unique-view-partial-mutation")
end

main()
