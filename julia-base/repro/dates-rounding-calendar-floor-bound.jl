using Dates

const id = "dates-rounding-calendar-floor-bound"
const d = Date(-1, 1, 1)
const p = Year(typemax(Int64))
const actual = Dates.value(floor(d, p))
println("VERSION=", VERSION, " date=", d, " precision=", p, " actual_stored_day=", actual)
println(actual == 6986704317917492676 && actual > Dates.value(d) ? "REPRODUCED $id" : "NOT_REPRODUCED $id")
