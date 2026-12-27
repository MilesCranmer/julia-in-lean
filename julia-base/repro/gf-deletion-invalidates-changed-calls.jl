# Deleting a method can keep compiled code for calls that it changes. `invalidate_deleted_dispatch`
# (src/gf.c) visits the callers of the methods that the deleted one overlapped, but leaves out the
# methods that beat it.
#
# Here f(::C1) is ambiguous between the second and the third method. The caller only knows that its
# argument is a TB. Inference gets the first method from the lookup, and expects an error for a C1.
# So the caller has an edge to the first method only. Without the second method, a C1 goes to the
# third, which returns a String, but the caller still expects the Int of the first and reads the
# String as one.

abstract type TA end
abstract type TB <: TA end
struct C1 <: TB end
const X = Ref(1)
@noinline f(::TB) = X[]     # not a constant, so that add uses what the call returns
f(::TA, ::Vararg{Int}) = 2
@noinline f(::C1, ::Vararg{Any}) = X[] == 1 ? "three" : ""
add(box) = f(box[]) + 1
box = Base.RefValue{TB}(C1())
outcome(f, args...) = try repr(Base.invokelatest(f, args...)) catch e; string(nameof(typeof(e))) end

println("ambiguous:       add ", outcome(add, box), ", direct call ", outcome(f, C1()))
Base.delete_method(only(m for m in methods(f) if m.sig == Tuple{typeof(f),TA,Vararg{Int}}))
stale = outcome(add, box)   # reads the first field of the String, its length, as an Int
println("method deleted:  add ", stale, ", direct call ", outcome(f, C1()))
Base.drop_all_caches()
fresh = outcome(add, box)
println("caches dropped:  add ", fresh, ", direct call ", outcome(f, C1()))
stale == "6" && fresh == "MethodError" && println("REPRODUCED gf-deletion-invalidates-changed-calls")
