using Dates

const id = "dates-rounding-time-ceil-bound"
const t = Time(23)
const p = Hour(24)
const actual = (Dates.value(floor(t, p)), Dates.value(ceil(t, p)), Dates.value(round(t, p)))
println("VERSION=", VERSION, " time=", t, " precision=", p, " actual_stored_ns=", actual)
println("classification=expected circular-Time normalization at midnight")
println(actual == (0, 0, 0) && ceil(t, p) < t ? "REPRODUCED $id" : "NOT_REPRODUCED $id")
