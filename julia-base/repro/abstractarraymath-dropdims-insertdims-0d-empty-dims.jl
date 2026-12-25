# Reproducer for abstractarraymath-dropdims-insertdims-0d-empty-dims
# dropdims(fill(42); dims=()) and insertdims(fill(42); dims=()) crash with
# internal AssertionError("N must be positive") inside Base._foldoneto(..., Val(0)),
# whereas dims=() is a valid no-op for every N >= 1.

ctrl_drop = dropdims([1, 2]; dims=())
ctrl_ins  = insertdims([1, 2]; dims=())
println("control dropdims([1, 2]; dims=())   => ", repr(ctrl_drop))
println("control insertdims([1, 2]; dims=()) => ", repr(ctrl_ins))

e1 = try dropdims(fill(42); dims=()) catch e; e end
e2 = try insertdims(fill(42); dims=()) catch e; e end
println("dropdims(fill(42); dims=())   => ", typeof(e1), ": ", e1)
println("insertdims(fill(42); dims=()) => ", typeof(e2), ": ", e2)

if ctrl_drop == [1, 2] && ctrl_ins == [1, 2] &&
   e1 isa AssertionError && e2 isa AssertionError
    println("REPRODUCED abstractarraymath-dropdims-insertdims-0d-empty-dims")
end
