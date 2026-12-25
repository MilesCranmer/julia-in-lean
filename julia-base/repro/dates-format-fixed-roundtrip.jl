# Pinned io.jl:215-229,399-400,801-806: lowercase y truncation is documented.
using Dates
id = "dates-format-fixed-roundtrip"
x = Date(10000, 1, 1)
f = dateformat"yyyymmdd"
s = Dates.format(x, f)
y = parse(Date, s, f)
matched = Dates.value(x) == 3652060 && s == "00000101" && y == Date(0, 1, 1)
println(matched ? "REPRODUCED $id" : "NOT_REPRODUCED $id")
println("version=", VERSION, " input=", x, " formatted=", repr(s), " parsed=", y,
        " documented_truncation=true")
