using Dates

# Same input and exact result as DateAcceptedRoundTrip_refuted.
id = "dates-constructor-roundtrip"
input = (typemax(Int64), Int64(1), Int64(1))
expected_count = Int64(-6986704317917493405)
expected_parts = (Int64(63131837319416), Int64(12056695473012772),
                  Int64(-7378697629483820630))
try
    d = Date(input...)
    actual = (Dates.value(d), yearmonthday(d))
    println("VERSION=", VERSION, " input=", input, " actual=", actual)
    reproduced = actual == (expected_count, expected_parts) && actual[2] != input
    println(reproduced ? "REPRODUCED $id" : "NOT_REPRODUCED $id")
catch e
    println("VERSION=", VERSION, " exception=", typeof(e))
    println("NOT_REPRODUCED $id")
end
