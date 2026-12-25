using REPL

println("JULIA ", VERSION, " COMMIT ", Base.GIT_VERSION_INFO.commit)

let
    # 1. Byte-by-byte write into maxbytes=0 writes 1 byte without throwing
    buf0 = IOBuffer()
    lim0 = REPL.LimitIO(buf0, 0)
    write(lim0, UInt8('a'))
    out0 = String(take!(buf0))
    println("LimitIO(buf, 0) after write(lim, UInt8('a')) => ", repr(out0), " (n=", lim0.n, ")")

    # 2. Byte-by-byte write into maxbytes=3 writes 4 bytes before throwing on the 5th
    buf3 = IOBuffer()
    lim3 = REPL.LimitIO(buf3, 3)
    threw_at = 0
    for k in 1:6
        try
            write(lim3, UInt8('a' + k - 1))
        catch e
            e isa REPL.LimitIOException || rethrow()
            threw_at = k
            break
        end
    end
    out3 = String(take!(buf3))
    println("LimitIO(buf, 3) byte-by-byte => ", repr(out3), " (len=", ncodeunits(out3), ", threw_at=", threw_at, ")")

    # 3. unsafe_write forgets to increment limiter.n when throwing, allowing unbounded writes
    buf5 = IOBuffer()
    lim5 = REPL.LimitIO(buf5, 5)
    for _ in 1:3
        try
            write(lim5, "123456")
        catch e
            e isa REPL.LimitIOException || rethrow()
        end
    end
    out5 = String(take!(buf5))
    println("LimitIO(buf, 5) after 3x write(\"123456\") => ", repr(out5), " (len=", ncodeunits(out5), ", lim.n=", lim5.n, ")")

    if out0 == "a" && out3 == "abcd" && threw_at == 5 && out5 == "123451234512345" && lim5.n == 0
        println("REPRODUCED repl-limitio-maxbytes-bypass")
    end
end
