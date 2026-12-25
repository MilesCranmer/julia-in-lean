struct OffsetPaths <: AbstractVector{String}
    data::Vector{String}
end

Base.size(paths::OffsetPaths) = size(paths.data)
Base.axes(paths::OffsetPaths) = (0:length(paths.data)-1,)
Base.IndexStyle(::Type{OffsetPaths}) = IndexLinear()
Base.getindex(paths::OffsetPaths, i::Int) = paths.data[i + 1]

paths = OffsetPaths(["root", "file.txt"])
actual = joinpath(paths)
expected = joinpath(collect(paths))

println("axes = ", axes(paths))
println("elements = ", collect(paths))
println("joinpath(offset vector) = ", repr(actual))
println("joinpath(collected vector) = ", repr(expected))

if actual == "file.txt/file.txt" && expected == "root/file.txt"
    println("REPRODUCED path-joinpath-offset-vector")
end
