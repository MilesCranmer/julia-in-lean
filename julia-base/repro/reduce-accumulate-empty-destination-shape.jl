function outcome(f)
    try
        (:ok, f())
    catch err
        (:error, nameof(typeof(err)), sprint(showerror, err))
    end
end

omitted_dims = outcome(() -> accumulate!(+, [99], Int[]))
explicit_dims = outcome(() -> accumulate!(+, [99], Int[]; dims=1))
nonempty_control = outcome(() -> accumulate!(+, [99], [1, 2]))

println("empty, dims omitted = ", repr(omitted_dims))
println("empty, dims=1 = ", repr(explicit_dims))
println("nonempty shape mismatch = ", repr(nonempty_control))

if omitted_dims == (:ok, [99]) && explicit_dims[1:2] == (:error, :DimensionMismatch) && nonempty_control[1:2] == (:error, :DimensionMismatch)
    println("REPRODUCED reduce-accumulate-empty-destination-shape")
end
