# Reproducer for parse-complex-leading-m-boundserror
# tryparse(Complex{T}, s) and parse(Complex{T}, s) throw BoundsError on ordinary
# strings whose last 'm'/'i'/'j' character is an 'm' at index 1 (e.g. "m", "max", "mean").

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
for s in ("m", "max", "mean", "month")
    k1, e1 = show_call("tryparse(ComplexF64, $(repr(s)))", () -> tryparse(ComplexF64, s))
    k2, e2 = show_call("parse(ComplexF64, $(repr(s)))", () -> parse(ComplexF64, s))
    global bad &= (k1 === :err && e1 isa BoundsError && k2 === :err && e2 isa BoundsError)
end
k3, e3 = show_call("tryparse(Complex{Int}, \"m\")", () -> tryparse(Complex{Int}, "m"))
bad &= (k3 === :err && e3 isa BoundsError)

# Control: leading space shifts 'm' to index 2, so prevind is in bounds
k4, r4 = show_call("tryparse(ComplexF64, \" max\")", () -> tryparse(ComplexF64, " max"))
bad &= (k4 === :ok && r4 === nothing)

bad && println("REPRODUCED parse-complex-leading-m-boundserror")
