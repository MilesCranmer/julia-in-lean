using Dates

dt = DateTime(2020, 1, 2, 3, 4, 5, 678)
err_us = try
    floor(dt, Microsecond(1))
    nothing
catch e
    e
end
err_ns = try
    floor(dt, Nanosecond(1))
    nothing
catch e
    e
end
control = floor(dt, Millisecond(1))
println("floor(dt, Millisecond(1)) = ", control)
println("floor(dt, Microsecond(1)) = ", err_us)
println("floor(dt, Nanosecond(1)) = ", err_ns)
if err_us isa InexactError && err_ns isa InexactError && control == dt
    println("REPRODUCED dates-floor-datetime-submillisecond-period")
else
    error("unexpected floor behavior: $err_us, $err_ns")
end
