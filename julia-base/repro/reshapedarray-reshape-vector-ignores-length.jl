a = Base.ReshapedArray([1, 2], (1, 2), ())

for (name, f) in [
    ("tuple dimensions", () -> reshape(a, (3,))),
    ("integer dimension", () -> reshape(a, 3)),
]
    result = f()
    reproduced = result == [1, 2] && size(result) == (2,)
    println(name, " => ", repr(result), "; size = ", size(result))
    if !reproduced
        error("reshape accepted an incompatible length without reporting the bug")
    end
end

println("REPRODUCED reshapedarray-reshape-vector-ignores-length")
