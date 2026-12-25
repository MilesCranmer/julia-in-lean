using Dates

t = Time(23, 30)
f = floor(t, Hour)
c = ceil(t, Hour)
dt = DateTime(2026, 1, 1, 23, 30)
dt_ceiling = ceil(dt, Hour)

rounded_input = Time(23)
rounded = round(rounded_input, Hour(7))
nearest_expected = Time(21)

println("time = ", t)
println("floor(time, Hour) = ", f, "; floor <= time = ", f <= t)
println("ceil(time, Hour) = ", c, "; ceil >= time = ", c >= t)
println("round(23:00, Hour(7)) = ", rounded, "; nearest expected = ", nearest_expected)
println("DateTime control = ", dt_ceiling, "; ceil >= input = ", dt_ceiling >= dt)
if f <= t && c < t && dt_ceiling == DateTime(2026, 1, 2) &&
        rounded == Time(4) && rounded != nearest_expected
    println("REPRODUCED dates-time-ceil-wraps")
end
