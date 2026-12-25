using Dates

const id = "dates-rounding-floor-idempotent"
const d = Date(Dates.UTD(typemin(Int64)))
const f = floor(d, Day(1000))
const ff = floor(f, Day(1000))
const actual = (Dates.value(f), Dates.value(ff))
println("VERSION=", VERSION, " stored_day=", Dates.value(d), " precision=Day(1000) actual=", actual)
println(actual == (9223372036854775251, 9223372036854774635) ? "REPRODUCED $id" : "NOT_REPRODUCED $id")
