a = 1:(Int(1) << 61)
T = NTuple{3,UInt8}
bytes = BigInt(length(a)) * sizeof(eltype(a))
@assert bytes % sizeof(T) != 0
r = reinterpret(T, a)
println("non-divisible mathematical byte count = ", bytes, "; target size = ", sizeof(T))
println("constructor accepted incompatible first dimension; size = ", size(r))
println("REPRODUCED reinterpretarray-constructor-validation")
