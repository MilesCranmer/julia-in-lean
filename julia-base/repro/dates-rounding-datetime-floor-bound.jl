using Dates

const id = "dates-rounding-datetime-floor-bound"
const d = DateTime(Dates.UTM(typemin(Int64)))
const actual = Dates.value(floor(d, Millisecond(3)))
println("VERSION=", VERSION, " stored_ms=", Dates.value(d), " precision=Millisecond(3) actual=", actual)
println(actual == typemax(Int64) && actual > Dates.value(d) ? "REPRODUCED $id" : "NOT_REPRODUCED $id")
