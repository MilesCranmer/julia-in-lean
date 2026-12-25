# Pinned io.jl:215-229,399-400,801-806: lowercase y truncation is documented.
using Dates
id = "dates-format-iso-roundtrip"
x = Date(-1, 1, 1)
f = dateformat"yyyy-mm-dd"
s = Dates.format(x, f)
y = parse(Date, s, f)
matched = Dates.value(x) == -730 && s == "0001-01-01" && y == Date(1, 1, 1)
println(matched ? "REPRODUCED $id" : "NOT_REPRODUCED $id")
println("version=", VERSION, " input=", x, " formatted=", repr(s), " parsed=", y,
        " documented_truncation=true")
