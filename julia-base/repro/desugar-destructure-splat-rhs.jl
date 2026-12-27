# With a splat on the right, the right side is read again after the first assignment.
function f()
    x = [5, 6]
    (x[1], y) = (1, x...)
    return y
end
function g()
    a = [1, 2, 3]
    (a[1], b...) = (7, a...)
    return b
end
y = f()
b = g()
println("(x[1], y) = (1, x...) with x = [5, 6]: y = ", y)
println("(a[1], b...) = (7, a...) with a = [1, 2, 3]: b = ", b)
y == 5 && b == (1, 2, 3) || println("REPRODUCED desugar-destructure-splat-rhs")
