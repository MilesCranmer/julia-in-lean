# The type of a vector of `Array{Array}`s cannot be built: `Vector{Array{Array}}`.
results = map((() -> Vector{Array{Array}}, () -> Array{Array}[], () -> Dict{Symbol,Array{Array}}())) do f
    try
        string(typeof(f()))
    catch e
        string(nameof(typeof(e)))
    end
end
foreach(println, results)
"StackOverflowError" in results && println("REPRODUCED types-nested-array-stack-overflow")
