A = [10, 20]
indices = (UInt8(1):UInt8(2),)

println("direct indexing: ", A[indices...])
println("ordinary Int range: ", get(A, (1:2,), 0))
try
    get(A, indices, 0)
    error("expected TypeError from UInt8 range index")
catch err
    err isa TypeError || rethrow()
    println("UInt8 range: ", typeof(err), ": ", sprint(showerror, err))
    println("REPRODUCED array-get-uint8-range-indcopy-typeerror")
end
