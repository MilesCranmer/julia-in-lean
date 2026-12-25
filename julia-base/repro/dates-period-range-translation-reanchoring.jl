using Dates

r = Date(2023, 1, 31):Month(1):Date(2023, 3, 31)
actual = collect(r + Month(1))
expected = [d + Month(1) for d in r]
println("range + Month(1) = ", actual)
println("elementwise + Month(1) = ", expected)

negative_actual = collect(r - Month(1))
negative_expected = [d - Month(1) for d in r]
println("range - Month(1) = ", negative_actual)
println("elementwise - Month(1) = ", negative_expected)

control = Date(2023, 1, 28):Month(1):Date(2023, 3, 28)
control_ok = collect(control + Month(1)) == [d + Month(1) for d in control]
println("day-28 control agrees: ", control_ok)

if actual != expected && negative_actual != negative_expected && control_ok
    println("REPRODUCED dates-period-range-translation-reanchoring")
end
