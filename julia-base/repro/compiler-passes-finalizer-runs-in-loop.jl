# A finalizer runs five times for one object. try_resolve_finalizer! (Compiler/src/ssair/passes.jl:
# 1746-1830) puts the finalizer into the nearest block that is on every path from a use to the exit.
# Here that is the body of the loop, so the finalizer runs once per turn, and the object is used after it.
id = "compiler-passes-finalizer-runs-in-loop"
const COUNT = Ref(0)
mutable struct Object
    x::Int
    Object(x) = finalizer(_ -> (COUNT[] += 1; nothing), new(x))
end
@noinline function f(n)
    m = Object(1)
    s = 0; i = 0
    @label top
    s += m.x + i
    i += 1
    i < n && @goto top
    return s
end
f(5)
println("the finalizer ran ", COUNT[], " times for one object")
println(COUNT[] == 5 ? "REPRODUCED $id" : "NOT REPRODUCED $id")
