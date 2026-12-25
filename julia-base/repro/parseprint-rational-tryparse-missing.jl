function outcome(f)
    try
        repr(f())
    catch e
        "throws " * string(typeof(e))
    end
end

for T in (Rational{Int}, Rational{BigInt})
    valid_parse = outcome(() -> parse(T, "1//2"))
    valid_tryparse = outcome(() -> tryparse(T, "1//2"))
    invalid_tryparse = outcome(() -> tryparse(T, "bad"))
    println(T, ": parse valid = ", valid_parse,
            "; tryparse valid = ", valid_tryparse,
            "; tryparse invalid = ", invalid_tryparse)
    @assert valid_parse == "1//2"
    @assert valid_tryparse == "throws MethodError"
    @assert invalid_tryparse == "throws MethodError"
end
println("REPRODUCED parseprint-rational-tryparse-missing")
