# Reproducer for bitset-union-non-int-promotion
# union(s::BitSet, sets...) = union!(copy(s), sets...) bypasses AbstractSet's
# emptymutable(s, promote_eltype(s, sets...)), crashing on Float64/Any/large UInt
# and failing to promote eltype on UInt, unlike intersect and symdiff on BitSet.

bs = BitSet([1, 2])

err_float = try; union(bs, [1.5, 2.0]); nothing; catch e; e; end
err_set   = try; union(bs, Set([1.5, 2.0])); nothing; catch e; e; end
err_any   = try; union(bs, Any[1, "a"]); nothing; catch e; e; end
err_uint  = try; union(bs, [UInt(1) << 63]); nothing; catch e; e; end

swapped = union(Set([1.5, 2.0]), bs)
symd    = symdiff(bs, [1.5, 2.0])
inter   = intersect(bs, [1.5, 2.0])
u_small = union(bs, UInt[2, 3])

println("union(BitSet([1, 2]), [1.5, 2.0])      => ", typeof(err_float), ": ", first(split(sprint(showerror, err_float), '\n')))
println("union(BitSet([1, 2]), Set([1.5, 2.0])) => ", typeof(err_set), ": ", first(split(sprint(showerror, err_set), '\n')))
println("union(BitSet([1, 2]), Any[1, \"a\"])     => ", typeof(err_any), ": ", first(split(sprint(showerror, err_any), '\n')))
println("union(BitSet([1, 2]), [UInt(1) << 63]) => ", typeof(err_uint), ": ", first(split(sprint(showerror, err_uint), '\n')))
println("union(Set([1.5, 2.0]), BitSet([1, 2])) => ", repr(swapped))
println("symdiff(BitSet([1, 2]), [1.5, 2.0])    => ", repr(symd))
println("intersect(BitSet([1, 2]), [1.5, 2.0])  => ", repr(inter))
println("union(BitSet([1, 2]), UInt[2, 3])      => ", typeof(u_small), " ", repr(u_small))

if err_float isa MethodError && err_set isa MethodError && err_any isa MethodError &&
   err_uint isa InexactError && swapped == Set([1.0, 1.5, 2.0]) &&
   symd == Set([1.0, 1.5]) && inter == Set([2.0]) && eltype(u_small) === Int
    println("REPRODUCED bitset-union-non-int-promotion")
else
    println("NOT REPRODUCED")
end
