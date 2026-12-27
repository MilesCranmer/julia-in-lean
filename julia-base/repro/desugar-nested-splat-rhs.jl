# `(a, b) = ((xs...)...,)` does not lower, although the tuple alone does.
xs = [[1, 2]]
println("((xs...)...,) = ", ((xs...)...,))
r = try
    include_string(Main, "let; (a, b) = ((xs...)...,); (a, b) end")
catch e
    e isa LoadError ? e.error : e
end
println("(a, b) = ((xs...)...,) gives ", r)
r == (1, 2) || println("REPRODUCED desugar-nested-splat-rhs")
