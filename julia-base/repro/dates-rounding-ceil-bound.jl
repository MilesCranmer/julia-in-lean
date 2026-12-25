using Dates

const id = "dates-rounding-ceil-bound"
const d = Date(Dates.UTD(typemax(Int64)))
const actual = Dates.value(ceil(d, Day(7)))
println("VERSION=", VERSION, " stored_day=", Dates.value(d), " precision=Day(7) actual=", actual)
println(actual == typemin(Int64) && actual < Dates.value(d) ? "REPRODUCED $id" : "NOT_REPRODUCED $id")
