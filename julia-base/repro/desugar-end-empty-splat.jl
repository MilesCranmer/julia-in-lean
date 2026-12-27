# `end` next to an empty splat is the size of the first dimension, not the last linear index.
a = [1 2; 3 4]
xs = ()
r = (a[end], a[xs..., end], a[end, xs...])
println("a[end], a[xs..., end], a[end, xs...] = ", r)
allequal(r) || println("REPRODUCED desugar-end-empty-splat")
