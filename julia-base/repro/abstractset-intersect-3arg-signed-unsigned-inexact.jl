# Reproducer for abstractset-intersect-3arg-signed-unsigned-inexact
# 3-argument intersect(::Set{Int}, ::Vector{Int}, ::Vector{UInt}) eagerly converts
# all elements of the Set (including negative excluded ones) to UInt64 via
# union!(emptymutable(s, T), s) in base/abstractset.jl:168.

s = Set([-5, 0, 1])
a = [0, 1]
b = UInt[0, 1]

err_3arg = try; intersect(s, a, b); nothing; catch e; e; end
reordered = intersect(s, b, a)
nested    = intersect(intersect(s, a), b)

err_disjoint = try; intersect(Set([-5]), [0], UInt[0]); nothing; catch e; e; end
# Length > 50 heuristic swaps b before a and succeeds:
big_ok = intersect(Set(-50:10), collect(0:5), UInt[0, 1])

println("intersect(Set([-5, 0, 1]), [0, 1], UInt[0, 1])     => ", typeof(err_3arg), ": ", err_3arg)
println("intersect(Set([-5, 0, 1]), UInt[0, 1], [0, 1])     => ", repr(reordered))
println("intersect(intersect(Set([-5, 0, 1]), [0, 1]), b)   => ", repr(nested))
println("intersect(Set([-5]), [0], UInt[0])                 => ", typeof(err_disjoint), ": ", err_disjoint)
println("intersect(Set(-50:10), collect(0:5), UInt[0, 1])   => ", repr(big_ok))

if err_3arg isa InexactError && err_disjoint isa InexactError &&
   reordered == Set(UInt[0, 1]) && nested == Set(UInt[0, 1]) && big_ok == Set(UInt[0, 1])
    println("REPRODUCED abstractset-intersect-3arg-signed-unsigned-inexact")
else
    println("NOT REPRODUCED")
end
