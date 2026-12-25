using Dates

# Same input and exact result as DateTimeMidnightRoundTrip_refuted.
# DateTime's documentation explicitly warns about fixed-point overflow.
id = "dates-datetime-midnight-roundtrip"
input = (typemax(Int64), Int64(1), Int64(1))
try
    d = DateTime(input...)
    actual = (Dates.value(d), yearmonthday(d))
    println("VERSION=", VERSION, " input=", input, " actual=", actual)
    reproduced = actual == (Int64(-63110016000), (-2, 12, 31))
    println(reproduced ? "REPRODUCED $id" : "NOT_REPRODUCED $id")
catch e
    println("VERSION=", VERSION, " exception=", typeof(e))
    println("NOT_REPRODUCED $id")
end
