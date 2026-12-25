using Dates

const id = "dates-rounding-floor-bound"
const d = Date(Dates.UTD(typemin(Int64)))
const actual = Dates.value(floor(d, Day(2)))
println("VERSION=", VERSION, " stored_day=", Dates.value(d), " precision=Day(2) actual=", actual)
println(actual == typemax(Int64) && actual > Dates.value(d) ? "REPRODUCED $id" : "NOT_REPRODUCED $id")
