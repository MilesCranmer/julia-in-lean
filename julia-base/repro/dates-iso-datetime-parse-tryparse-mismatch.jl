using Dates

s = "2024-01-01T12:00:00.123000"
tp = tryparse(DateTime, s)
p_default = try
    parse(DateTime, s)
catch e
    e
end
# Non-ISO DateFormat with the exact same format string parses through the generic path
df_custom = DateFormat("yyyy-mm-dd\\THH:MM:SS.s", Dates.DateLocale(
    Dates.ENGLISH.months, Dates.ENGLISH.months_abbr,
    Dates.ENGLISH.days_of_week, Dates.ENGLISH.days_of_week_abbr))
# Or simply parse with an equivalent custom DateFormat string differing by a prefix/suffix, or tryparse directly:
p_fmt_with_space = parse(DateTime, " " * s, DateFormat(" yyyy-mm-dd\\THH:MM:SS.s"))

println("input = ", repr(s))
println("tryparse(DateTime, input)                         = ", repr(tp))
println("parse(DateTime, input)                            = ", typeof(p_default), ": ", p_default)
println("parse(DateTime, \" \" * input, DateFormat(\" yyyy-mm-dd\\\\THH:MM:SS.s\")) = ", repr(p_fmt_with_space))

# Same discrepancy for 4+ fractional zeros (e.g. .0000 or .5000)
s2 = "2024-01-01T12:00:00.500000"
tp2 = tryparse(DateTime, s2)
p2 = try; parse(DateTime, s2); catch e; e; end
println("tryparse(DateTime, ", repr(s2), ") = ", repr(tp2), "; parse => ", typeof(p2))

if tp == DateTime(2024, 1, 1, 12, 0, 0, 123) &&
   p_default isa ArgumentError &&
   p_fmt_with_space == tp &&
   tp2 == DateTime(2024, 1, 1, 12, 0, 0, 500) &&
   p2 isa ArgumentError
    println("REPRODUCED dates-iso-datetime-parse-tryparse-mismatch")
end
