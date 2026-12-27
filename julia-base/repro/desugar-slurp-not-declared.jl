# The slurped variable of a `for` loop or `let` changes the variable of the same name outside.
function f()
    b = 0
    for (a, b...) in [(1, 2, 3)]
    end
    return b
end
function g()
    b = 0
    let (a, b...) = (1, 2, 3)
    end
    return b
end
println("b after the loop: ", f())
println("b after the let block: ", g())
f() == 0 && g() == 0 || println("REPRODUCED desugar-slurp-not-declared")
