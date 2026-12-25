using Dates

a = Date(0) + Day(Int64(-92233720368548195))
b = a + Day(1)
r = a:Month(1):b
println("start day value = ", Dates.value(a))
println("requested stop day value = ", Dates.value(b))
println("length = ", length(r))
println("stored last day value = ", Dates.value(last(r)))
println("last indexed day value = ", Dates.value(r[end]))
println("last(r) == r[end] = ", last(r) == r[end])
println("last(r) in r = ", last(r) in r)
first_bug = last(r) != r[end]

huge_start = Date(1, 1, 1) + Day(92233720368547392)
huge_range = huge_start:Month(-1000000000000000):(huge_start - Day(1))
huge_values = map(Dates.value, collect(huge_range))
control = Date(2000, 1, 1):Month(-1):Date(1999, 11, 15)

println("huge start day value = ", Dates.value(huge_start))
println("huge range type = ", typeof(huge_range))
println("huge range length = ", length(huge_range))
println("huge stored last day value = ", Dates.value(last(huge_range)))
println("huge collected day values = ", huge_values)
println("huge start in range = ", huge_start in huge_range)
println("huge first in range = ", first(huge_range) in huge_range)
println("control elements = ", collect(control))
println("control first in range = ", first(control) in control)

second_bug =
    length(huge_range) == 1 &&
    Dates.value(last(huge_range)) == 91254133976488456 &&
    huge_values == [Dates.value(huge_start)] &&
    !(huge_start in huge_range) &&
    !(first(huge_range) in huge_range) &&
    collect(control) == [Date(2000, 1, 1), Date(1999, 12, 1)] &&
    first(control) in control
first_bug && second_bug && println("REPRODUCED dates-range-last-iteration")
