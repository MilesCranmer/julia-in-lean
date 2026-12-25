source = Iterators.Stateful([1, 2, 3])
filtered_source = Iterators.filter(isodd, source)
empty_filter = Iterators.filter(isodd, Int[])
rows = collect(zip(filtered_source, empty_filter))
remaining = collect(source)

control_source = Iterators.Stateful([1, 2, 3])
control_rows = collect(zip(control_source, Int[]))
control_remaining = collect(control_source)

println("filtered zip rows = ", repr(rows))
println("filtered source remaining = ", repr(remaining))
println("direct zip rows = ", repr(control_rows))
println("direct source remaining = ", repr(control_remaining))

if isempty(rows) && remaining == [2, 3] && isempty(control_rows) && control_remaining == [1, 2, 3]
    println("REPRODUCED iterators-zip-filter-stateful-consumes")
end
