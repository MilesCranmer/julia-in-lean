using Dates, TOML

time = Time(12, 34, 56, 789, 123, 456)
text = sprint(io -> TOML.print(io, Dict("time" => time)))
parsed = TOML.parse(text)["time"]
println("Time = ", repr(time))
println("TOML = ", repr(text))
println("parsed = ", repr(parsed))
parsed == time && error("the printed time kept its full precision")
println("REPRODUCED toml-print-time-submillisecond-precision")
