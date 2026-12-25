# Reproducer for styledstrings-tryparse-simplecolor-extra-hash
# tryparse(SimpleColor, s) includes '#' in its allowed character set for all 7 bytes,
# so malformed strings like "#12#456" and "#######" throw ArgumentError instead of
# returning nothing; styled("{(fg=#12#456):hi}") also crashes with ArgumentError.

using StyledStrings: SimpleColor, styled

function show_call(label, f)
    try
        r = f()
        println(label, " => ", repr(r))
        return (:ok, r)
    catch e
        println(label, " => ", typeof(e), ": ", sprint(showerror, e))
        return (:err, e)
    end
end

bad = true
for s in ("#12#456", "#######", "#00000#", "#ff#0ff")
    k, e = show_call("tryparse(SimpleColor, $(repr(s)))", () -> tryparse(SimpleColor, s))
    global bad &= (k === :err && e isa ArgumentError)
end

k_st, e_st = show_call("styled(\"{(fg=#12#456):hi}\")", () -> styled("{(fg=#12#456):hi}"))
bad &= (k_st === :err && e_st isa ArgumentError)

# Control: non-hex character other than '#' properly returns nothing
k_ok, r_ok = show_call("tryparse(SimpleColor, \"#12g456\")", () -> tryparse(SimpleColor, "#12g456"))
bad &= (k_ok === :ok && r_ok === nothing)

bad && println("REPRODUCED styledstrings-tryparse-simplecolor-extra-hash")
