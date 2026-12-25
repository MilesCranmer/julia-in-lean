using Mmap

# Compare empty Array mmap (works) and non-empty BitArray mmap (works)
# against file-backed empty BitArray mmap (crashes with BoundsError on chunks[end]).
rw_arr, rw_nonempty, rw_err, ro_err = mktemp() do path, io
    write(io, zeros(UInt8, 16))
    flush(io)
    seekstart(io)
    a = Mmap.mmap(io, Vector{UInt8}, (0,))
    b = Mmap.mmap(io, BitArray, (1,))
    e1 = try
        Mmap.mmap(io, BitArray, (0,))
        nothing
    catch e
        e
    end
    e2 = open(path, "r") do rio
        try
            Mmap.mmap(rio, BitMatrix, (0, 5))
            nothing
        catch e
            e
        end
    end
    (a, b, e1, e2)
end

println("file mmap(io, Vector{UInt8}, (0,)) => ", typeof(rw_arr), " size=", size(rw_arr))
println("file mmap(io, BitArray, (1,))      => ", typeof(rw_nonempty), " size=", size(rw_nonempty))
println("rw mmap(io, BitArray, (0,))        => ", typeof(rw_err), ": ", rw_err)
println("ro mmap(io, BitMatrix, (0, 5))     => ", typeof(ro_err), ": ", ro_err)

if size(rw_arr) == (0,) && size(rw_nonempty) == (1,) &&
   rw_err isa BoundsError && ro_err isa BoundsError
    println("REPRODUCED mmap-bitarray-empty-boundserror")
end
