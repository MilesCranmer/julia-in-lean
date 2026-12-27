# The value of a destructuring assignment is read after the assignment changed the variable.
function f()
    v = ((1, 2), 3)
    z = begin
        ((v, a), b) = v
    end
    return z
end
function g()
    v = (1, 2)
    return ((v::Any, b) = v)
end
z = f()
println("value of ((v, a), b) = v with v = ((1, 2), 3): ", z)
println("value of (v::Any, b) = v with v = (1, 2): ", g())
z == ((1, 2), 3) || println("REPRODUCED desugar-destructure-value")
