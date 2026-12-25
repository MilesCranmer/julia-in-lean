using REPL

println("JULIA ", VERSION, " COMMIT ", Base.GIT_VERSION_INFO.commit)

let
    # 1. Crash on literal string containing \E followed by regex metacharacter `(`
    crashed = false
    crash_msg = ""
    try
        REPL.apropos(IOBuffer(), "\\E(")
    catch e
        crashed = e isa ErrorException && occursin("PCRE compilation error", e.msg)
        crash_msg = sprint(showerror, e)
    end
    println("apropos(\"\\\\E(\") => ", crashed ? crash_msg : "no error")

    # 2. Regex injection via \E|println breaks out of \Q literal quoting
    io_inj = IOBuffer()
    REPL.apropos(io_inj, "zzz_no_such_doc_999\\E|println")
    out_inj = String(take!(io_inj))
    io_plain = IOBuffer()
    REPL.apropos(io_plain, "zzz_no_such_doc_999")
    out_plain = String(take!(io_plain))
    injected = isempty(out_plain) && occursin("println", out_inj)
    println("apropos(\"zzz_no_such_doc_999\\\\E|println\") matched println => ", injected, " (", ncodeunits(out_inj), " bytes vs ", ncodeunits(out_plain), " bytes)")

    # 3. Dropped literal \E matches docs containing "println" instead of literal "print\\Eln"
    io_drop = IOBuffer()
    REPL.apropos(io_drop, "print\\Eln")
    out_drop = String(take!(io_drop))
    dropped = occursin("println", out_drop)
    println("apropos(\"print\\\\Eln\") matched println => ", dropped)

    if crashed && injected && dropped
        println("REPRODUCED repl-apropos-regex-escape")
    end
end
