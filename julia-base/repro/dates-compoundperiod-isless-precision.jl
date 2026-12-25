using Dates

shorter = Dates.CompoundPeriod(Day(200))
longer = Dates.CompoundPeriod(Day(200), Nanosecond(1))
resolvable = Dates.CompoundPeriod(Day(200), Nanosecond(4))
small_shorter = Dates.CompoundPeriod(Day(1))
small_longer = Dates.CompoundPeriod(Day(1), Nanosecond(1))

println("shorter == longer = ", shorter == longer)
println("isequal(shorter, longer) = ", isequal(shorter, longer))
println("isless(shorter, longer) = ", isless(shorter, longer))
println("isless(longer, shorter) = ", isless(longer, shorter))
println("isless(shorter, resolvable) = ", isless(shorter, resolvable))
println("small-duration control = ", isless(small_shorter, small_longer))
println("sort([longer, shorter]) = ", sort([longer, shorter]))
println("tons(shorter) = ", Dates.tons(shorter), "; tons(longer) = ", Dates.tons(longer))

if !isequal(shorter, longer) && !isless(shorter, longer) && !isless(longer, shorter) &&
        isless(shorter, resolvable) && isless(small_shorter, small_longer)
    println("REPRODUCED dates-compoundperiod-isless-precision")
end
