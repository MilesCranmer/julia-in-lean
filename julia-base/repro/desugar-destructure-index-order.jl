# `(x[i], i) = v` uses the new `i` as the index. With a tuple on the right it uses the old one.
function f(v)
    x = [1, 2]
    i = 1
    (x[i], i) = v
    return x
end
function g()
    x = [1, 2]
    i = 1
    (x[i], i) = (9, 2)
    return x
end
println("(x[i], i) = v:      x = ", f((9, 2)))
println("(x[i], i) = (9, 2): x = ", g())
f((9, 2)) == g() == [9, 2] || println("REPRODUCED desugar-destructure-index-order")
