# `w = (x, y) = x` gives `w` the new `x`.
function f()
    x = (1, 2)
    w = (x, y) = x
    return w
end
w = f()
println("w = (x, y) = x with x = (1, 2): w = ", w)
w == (1, 2) || println("REPRODUCED desugar-chain-rhs-variable")
