using Dates

descending = Date(2023, 5, 31):Month(-1):Date(2023, 4, 30)
original = collect(descending)
reversed = collect(reverse(descending))
sorted = collect(sort(descending))
println("original = ", original)
println("reverse(range) = ", reversed, "; reverse(vector) = ", reverse(original))
println("sort(range) = ", sorted, "; sort(vector) = ", sort(original))

ascending = Date(2023, 1, 31):Month(1):Date(2023, 3, 31)
selected = [ascending[2], ascending[3]]
sliced = collect(ascending[2:3])
println("range[2:3] = ", sliced, "; scalar selections = ", selected)
control = Date(2023, 1, 28):Month(1):Date(2023, 3, 28)
control_ok = collect(control[2:3]) == [control[2], control[3]]
println("day-28 slice agrees with scalar indexing: ", control_ok)

if original == [Date(2023, 5, 31), Date(2023, 4, 30)] &&
   reversed != reverse(original) && sorted != sort(original) &&
   selected == [Date(2023, 2, 28), Date(2023, 3, 31)] && sliced != selected && control_ok
    println("REPRODUCED dates-month-range-reanchoring")
end
