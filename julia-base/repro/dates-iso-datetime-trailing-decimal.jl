using Dates

input = "2020-01-02T03:04:05."
parsed = parse(DateTime, input)
tryparsed = tryparse(DateTime, input)
println("input = ", repr(input))
println("parse(DateTime, input) = ", parsed)
println("tryparse(DateTime, input) = ", tryparsed)
if parsed == DateTime(2020, 1, 2, 3, 4, 5) && tryparsed == parsed
    println("REPRODUCED dates-iso-datetime-trailing-decimal")
else
    error("unexpected parse result")
end
