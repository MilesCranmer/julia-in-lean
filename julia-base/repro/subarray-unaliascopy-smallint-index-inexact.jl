a_copy = collect(1:256)
idx = repeat(UInt8[1, 2], 128)
a_copy[1:256] .= a_copy[idx]

a_views = collect(1:256)
err_views = try
    @views a_views[1:256] .= a_views[idx]
    nothing
catch e
    e
end

small = [10, 20]
idx1 = fill(UInt8(1), 256)
collected = collect(view(small, idx1))
err_unalias = try
    Base.unaliascopy(view(small, idx1))
    nothing
catch e
    e
end

println("without @views first 4 : ", a_copy[1:4])
println("with    @views         : ", err_views === nothing ? "ok" : sprint(showerror, err_views))
println("collect(view) length   : ", length(collected), " first=", collected[1])
println("Base.unaliascopy(view) : ", err_unalias === nothing ? "ok" : sprint(showerror, err_unalias))

if a_copy[1:4] == [1, 2, 1, 2] &&
   err_views isa InexactError && err_unalias isa InexactError
    println("REPRODUCED subarray-unaliascopy-smallint-index-inexact")
end
