using Mmap

# Control: single negative dimension rejects cleanly without growing the file.
sz_single_before, sz_single_after, err_single = mktemp() do path, io
    b = filesize(io)
    err = try
        Mmap.mmap(io, Matrix{Int64}, (-2, 3))
        nothing
    catch e
        e
    end
    a = filesize(io)
    (b, a, err)
end
println("(-2, 3): filesize ", sz_single_before, " -> ", sz_single_after, " err=", typeof(err_single), ": ", err_single)

# Bug: two negative dimensions produce positive len = (-2)*(-2)*8 = 32,
# so mmap grows/truncates the file on disk to 32 bytes and calls jl_mmap (leaking
# the mapping because unsafe_wrap throws before the munmap finalizer is registered).
sz_even_before, sz_even_after, err_even = mktemp() do path, io
    b = filesize(io)
    err = try
        Mmap.mmap(io, Matrix{Int64}, (-2, -2))
        nothing
    catch e
        e
    end
    a = filesize(io)
    (b, a, err)
end
println("(-2, -2): filesize ", sz_even_before, " -> ", sz_even_after, " err=", typeof(err_even), ": ", err_even)

if sz_single_before == 0 && sz_single_after == 0 && err_single isa ArgumentError &&
   sz_even_before == 0 && sz_even_after == 32 && err_even isa ArgumentError
    println("REPRODUCED mmap-negative-even-dims-grows-file")
end
