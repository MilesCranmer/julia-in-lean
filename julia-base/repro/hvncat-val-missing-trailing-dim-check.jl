# Reproducer for hvncat-val-missing-trailing-dim-check
# _typed_hvncat(::Type{T}, ::Val{N}, as...) validates cat_size(as[i], d) == 1
# only for d in 1:N-1, never checking trailing dimensions d > N.

a1 = [Array{String}(undef, 1, 1, 1, 0) ;;; "hi"]
println("1) [Array{String}(undef, 1, 1, 1, 0) ;;; \"hi\"]: size=", size(a1),
        " isassigned=", [isassigned(a1, i) for i in eachindex(a1)],
        " a1[1]=", repr(a1[1]))

a2 = hvncat(1, Array{String}(undef, 1, 0), "hi")
println("2) hvncat(1, Array{String}(undef, 1, 0), \"hi\"): size=", size(a2),
        " isassigned=", [isassigned(a2, i) for i in eachindex(a2)],
        " a2[1]=", repr(a2[1]))

e3 = try
    [zeros(Int, 1, 1, 1, 2) ;;; 3]
    nothing
catch e
    e
end
println("3) [zeros(Int, 1, 1, 1, 2) ;;; 3] => ", typeof(e3), ": ", e3)

e4 = try
    hvncat(1, [1 2], 3)
    nothing
catch e
    e
end
println("4) hvncat(1, [1 2], 3) => ", typeof(e4), ": ", e4)

if size(a1) == (1, 1, 2, 1) && isassigned(a1, 1) && !isassigned(a1, 2) &&
   size(a2) == (2, 1) && isassigned(a2, 1) && !isassigned(a2, 2) &&
   e3 isa BoundsError && e4 isa BoundsError
    println("REPRODUCED hvncat-val-missing-trailing-dim-check")
end
