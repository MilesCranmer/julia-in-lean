# `end` inside a function or a comprehension in an index does not lower.
r = try
    include_string(Main, "let a = [3, 2, 1]; a[map(x -> x * end, [1])] end")
catch e
    e isa LoadError ? e.error : e
end
println("a[map(x -> x * end, [1])] gives ", first(sprint(show, r), 300))
r == [1] || println("REPRODUCED desugar-begin-end-closure")
