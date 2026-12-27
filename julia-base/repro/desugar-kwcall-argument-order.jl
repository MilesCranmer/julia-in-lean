# A keyword argument that assigns a variable changes an earlier positional argument.
f(x; k) = (x, k)
g(x, k) = (x, k)
function test()
    x = 1
    p = g(x, begin x = 2 end)
    x = 1
    q = f(x; k = begin x = 2 end)
    return p, q
end
p, q = test()
println("g(x, begin x = 2 end) = ", p)
println("f(x; k = begin x = 2 end) = ", q)
p == q || println("REPRODUCED desugar-kwcall-argument-order")
