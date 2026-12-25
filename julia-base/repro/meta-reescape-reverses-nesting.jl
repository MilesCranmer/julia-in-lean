ex1 = Expr(:var"hygienic-scope", Expr(:escape, :x), Main)
u1 = Meta.unescape(ex1)
r1 = Meta.reescape(u1, ex1)
expected_inverted1 = Expr(:escape, Expr(:var"hygienic-scope", :x, Main))
println("ex1 = ", ex1)
println("reescape(unescape(ex1), ex1) = ", r1)

module _ModA end
module _ModB end
ex2 = Expr(:var"hygienic-scope", Expr(:var"hygienic-scope", :x, _ModB), _ModA)
u2 = Meta.unescape(ex2)
r2 = Meta.reescape(u2, ex2)
expected_swapped2 = Expr(:var"hygienic-scope", Expr(:var"hygienic-scope", :x, _ModA), _ModB)
println("ex2 = ", ex2)
println("reescape(unescape(ex2), ex2) = ", r2)

ex3 = Expr(:block, LineNumberNode(1, :none), Expr(:escape, :x))
u3 = Meta.unescape(ex3)
r3 = Meta.reescape(u3, ex3)
println("ex3 = ", ex3)
println("reescape(unescape(ex3), ex3) = ", r3)

if u1 === :x && r1 == expected_inverted1 && r1 != ex1 &&
   u2 === :x && r2 == expected_swapped2 && r2 != ex2 &&
   u3 === :x && r3 === :x
    println("REPRODUCED meta-reescape-reverses-nesting")
end
