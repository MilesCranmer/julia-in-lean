# Pinned io.jl:114-129 uses the unsigned-magnitude scanner before applying sign.
# Test the year parser directly, avoiding Date-constructor overflow.
using Dates
id = "dates-parse-signed-year-min"
# The token formatter accepts any object with a year accessor; this carrier
# exposes the exact Int64 year without running a Date constructor.
struct ModelYear
    value::Int64
end
Dates.year(y::ModelYear) = y.value
y = typemin(Int64)
part = Dates.DatePart{'Y'}(1, false)
s = sprint(io -> Dates.format(io, part, ModelYear(y)))
observed = Dates.tryparsenext(part, s, firstindex(s), lastindex(s), Dates.ENGLISH)
public_observed = try
    parse(Date, s * "-01-01", dateformat"YYYY-mm-dd")
catch e
    e
end
matched = s == "-9223372036854775808" && observed === nothing && public_observed isa ArgumentError
println(matched ? "REPRODUCED $id" : "NOT_REPRODUCED $id")
println("version=", VERSION, " year=", y, " text=", repr(s),
        " year_parser=", repr(observed), " public_parser=", repr(public_observed))
