using DelimitedFiles

values = ["left" "right"]
println("String delimiter control = ", repr(sprint(io -> writedlm(io, values, "::"))))
println("integer delimiter numeric control = ", repr(sprint(io -> writedlm(io, [2 3], 1))))

try
    output = sprint(io -> writedlm(io, values, 1))
    println("integer delimiter string output = ", repr(output))
catch err
    println("integer delimiter string error type = ", nameof(typeof(err)))
    err isa MethodError && println("REPRODUCED delimitedfiles-writedlm-integer-delimiter-strings")
end
