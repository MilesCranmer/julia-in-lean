r = -1:1
v = collect(r)
from_range = searchsorted(r, -0.0)
from_vector = searchsorted(v, -0.0)
control = searchsorted(r, 0.0)
println("searchsorted(-1:1, -0.0) = ", from_range)
println("searchsorted([-1, 0, 1], -0.0) = ", from_vector)
println("searchsorted(-1:1, 0.0) = ", control)
println("isless(-0.0, 0) = ", isless(-0.0, 0))
if first(from_range) == 2 && last(from_range) == 2 &&
   first(from_vector) == 2 && last(from_vector) == 1 && control == 2:2 && isless(-0.0, 0)
    println("REPRODUCED sort-searchsorted-integer-range-negative-zero")
end
