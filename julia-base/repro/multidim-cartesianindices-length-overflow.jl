# length(::CartesianIndices) is prod(size) in wrapping Int arithmetic, so large index
# ranges report a wrong length; isempty is true for a nonempty CartesianIndices and
# linear indexing (which checks against 1:length) rejects every index.
R = CartesianIndices((2^32, 2^32))
r = iterate(R)
lin = try R[2] catch e; e end
println("length = ", length(R), ", isempty = ", isempty(R), ", first iterate = ", r === nothing ? nothing : r[1],
        ", R[2, 1] = ", R[2, 1], ", R[2] = ", repr(lin))
L = length(CartesianIndices((typemax(Int), 2)))
println("length(CartesianIndices((typemax(Int), 2))) = ", L)
if isempty(R) && r !== nothing && lin isa BoundsError && L < 0
    println("REPRODUCED multidim-cartesianindices-length-overflow")
end

let region = CartesianIndices((axes(0:typemax(Int), 1),)), index = 1
    @assert length(region) == typemin(Int)
    @assert !(index in axes(region, 1)) && region[index] == CartesianIndex(1)
    println("declared axes = ", axes(region), "; region[1] = ", region[index])
    println("REPRODUCED multidimensional-region-scalar-declared-axes")
end
let axis = axes(0:typemax(Int), 1)
    region = CartesianIndices((axis, 1:1:1))
    result = LinearIndices(region)
    @assert size(region) == (typemin(Int), 1) && size(result) == (0, 1)
    println("size(region) = ", size(region), "; size(LinearIndices(region)) = ", size(result))
    println("REPRODUCED multidimensional-linearindices-general-constructor")
end
let left = CartesianIndices((typemin(Int):typemax(Int),)), right = CartesianIndices((0:0,))
    point = CartesianIndex(typemin(Int))
    @assert length(left) == 0 && issubset(left, right)
    @assert point in left && !(point in right)
    println("subset length = ", length(left), "; issubset = true; missing point = ", point)
    println("REPRODUCED multidimensional-region-subset-geometry")
end

let region = CartesianIndices((typemin(Int):typemax(Int),))
    first_item = iterate(region)
    collected = collect(region)
    println("silent collect size/iterate/result: ", size(region), "; ", first_item, "; ",
            (size(collected), isempty(collected)))
    if size(region) == (0,) && first_item !== nothing &&
            size(collected) == (0,) && isempty(collected)
        println("REPRODUCED multidimensional-collection-geometry")
    end
end

let code = raw"""
    function main()
        println("check_bounds option: ", Base.JLOptions().check_bounds)
        r = CartesianIndices((StepRange(typemin(Int), 1, typemax(Int)),))
        iter = iterate(r)
        println("size(r): ", size(r))
        println("iterate(r): ", iter)
        collect_failed_safely = false
        try
            collect(r)
            println("collect: returned")
        catch e
            println("collect: ", nameof(typeof(e)))
            collect_failed_safely = e isa BoundsError
        end
        if size(r) == (0,) && iter !== nothing && collect_failed_safely
            println("REPRODUCED multidimensional-collection-memory-safety")
        end

        p = Base.ReshapedArray(CartesianIndices((1:1,)), (1,), ())
        selector = axes(0:typemax(Int), 1)
        v = view(p, selector)
        first_view_item = iterate(v)
        println("view selector: ", selector)
        println("view length/isempty: ", (length(v), isempty(v)))
        println("iterate(view): ", first_view_item)
        view_failed_safely = false
        try
            next_item = iterate(v, 2)
            println("iterate(view, 2): ", next_item)
        catch e
            println("iterate(view, 2): ", nameof(typeof(e)))
            view_failed_safely = e isa BoundsError
        end
        if length(v) == typemin(Int) && !isempty(v) &&
                first_view_item == (CartesianIndex(1), 2) && view_failed_safely
            println("REPRODUCED multidimensional-native-cartesian-bounds-membership")
        end
    end
    main()
"""
    run(`$(Base.julia_cmd()) --startup-file=no --check-bounds=yes -e $code`)
end

let axis = Base.unchecked_oneto(-1)
    result = Base.simd_index(CartesianIndices((axis,)), CartesianIndex(), 0)
    println("negative unchecked OneTo stop = ", axis.stop, "; simd_index = ", result)
    result == CartesianIndex(1) &&
        println("REPRODUCED multidimensional-native-simd-index")
end
