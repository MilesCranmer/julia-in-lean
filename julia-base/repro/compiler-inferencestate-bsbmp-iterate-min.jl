# A `for` loop over a BitSetBoundedMinPrioritySet skips its least element.
# Compiler/src/inferencestate.jl:68 iterates `elems`, but an exact `min` is not stored there.
# check_inconsistentcy! (Compiler/src/optimize.jl:1056) starts from `for def in inconsistent`, so it
# misses the first inconsistent statement. `f` below gets `:consistent`, and `f(3)` is folded.
id = "compiler-inferencestate-bsbmp-iterate-min"
const G = Ref(1)
Base.@assume_effects :terminates_locally function f(n::Int)
    r = 0
    i = 0
    while i < n
        r = G[]
        i += 1
    end
    return r
end
g() = f(3)
println("infer_effects(f) = ", Base.infer_effects(f, (Int,)))
first_ = g()
G[] = 2
second = g()
println("G[] = 1: g() = ", first_)
println("G[] = 2: g() = ", second, ", f(3) = ", Base.invokelatest(f, 3))
s = Base.Compiler.BitSetBoundedMinPrioritySet(5)
Base.Compiler.push!(s, 3)
it = Base.Compiler.iterate(s)
println("iterate of the set {3} = ", it)
println(second == 1 && Base.invokelatest(f, 3) == 2 && it === nothing ? "REPRODUCED $id" : "NOT REPRODUCED $id")
