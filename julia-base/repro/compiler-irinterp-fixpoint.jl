# Semi-concrete evaluation gives a loop that ends in its first iteration a wider type than constant
# propagation does. When irinterp deletes the back edge, update_phi! removes the value from the
# φ-nodes and marks them as refined (Compiler/src/ssair/irinterp.jl:126), but nothing looks at them
# again: `s` keeps the type it had with the back edge. The two functions differ only in :foldable,
# which selects semi-concrete evaluation.
id = "compiler-irinterp-fixpoint"
body = quote
    s = nothing
    i = 0
    while i < k
        i += 1
        s = s === nothing ? x : s + 0.5
        once && break
    end
    return s
end
@eval Base.@assume_effects :foldable h1(x::Int, k::Int, once::Bool) = $body
@eval Base.@constprop :aggressive h2(x::Int, k::Int, once::Bool) = $body
f1(x) = h1(x, 5, true)
f2(x) = h2(x, 5, true)
t1 = only(Base.return_types(f1, (Int,)))
t2 = only(Base.return_types(f2, (Int,)))
println("semi-concrete evaluation: ", t1, ", constant propagation: ", t2)
println(t2 <: t1 && t1 !== t2 ? "REPRODUCED $id" : "NOT REPRODUCED $id")
