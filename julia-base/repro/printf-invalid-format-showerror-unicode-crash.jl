using Printf

cases = ["hello %π world", "%é ", "%😀!", "x=%α;"]
crashed = 0

for fs in cases
    err = try
        Printf.Format(fs)
        nothing
    catch e
        e
    end
    @assert err isa Printf.InvalidFormatStringError
    try
        msg = sprint(showerror, err)
        println(repr(fs), " => OK: ", repr(msg))
    catch e2
        println(repr(fs), " => showerror threw ", typeof(e2), ": ", e2)
        if e2 isa StringIndexError
            global crashed += 1
        end
    end
end

if crashed == length(cases)
    println("REPRODUCED printf-invalid-format-showerror-unicode-crash")
end
