using Dates

const id = "dates-rounding-datetime-ceil-bound"
const d = DateTime(Dates.UTM(typemax(Int64)))
const actual = Dates.value(ceil(d, Millisecond(2)))
println("VERSION=", VERSION, " stored_ms=", Dates.value(d), " precision=Millisecond(2) actual=", actual)
println(actual == typemin(Int64) && actual < Dates.value(d) ? "REPRODUCED $id" : "NOT_REPRODUCED $id")
