# With a splat, `f()[g()...]` runs `g` before `f`.
order = []
lg(x) = (push!(order, x); x)
lg([4, 5])[(lg(1),)...]
println("order of evaluation: ", order)
order == [[4, 5], 1] || println("REPRODUCED desugar-index-splat-before-array")
