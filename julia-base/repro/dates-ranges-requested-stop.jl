using Dates

const id = "dates-ranges-requested-stop"
const a = Date(2023, 1, 31)
const requested = Date(2023, 3, 28)
const r = a:Month(1):requested
const actual = (last(r), length(r), collect(r))
const expected = (Date(2023, 3, 31), 3,
                  [Date(2023, 1, 31), Date(2023, 2, 28), Date(2023, 3, 31)])
println("VERSION=", VERSION, " input=", (a, Month(1), requested), " actual=", actual)
println(actual == expected && last(r) > requested ? "REPRODUCED $id" : "NOT_REPRODUCED $id")
