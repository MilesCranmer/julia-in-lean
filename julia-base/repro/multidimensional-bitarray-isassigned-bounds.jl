show_try(label, f) = println(label, ": ", try repr(f()) catch e; string(typeof(e)) end)

B = falses(2, 2)
i = typemin(Int) + 1
show_try("checkbounds(Bool, B, 1, i)", () -> checkbounds(Bool, B, 1, i))
show_try("isassigned(B, 1, i)", () -> isassigned(B, 1, i))
show_try("B[1, i]", () -> B[1, i])
show_try("isassigned(Matrix{Bool}(B), 1, i)", () -> isassigned(Matrix{Bool}(B), 1, i))

C = falses(2, 2, 2)
show_try("checkbounds(Bool, C, 1, 1)", () -> checkbounds(Bool, C, 1, 1))
show_try("isassigned(C, 1, 1)", () -> isassigned(C, 1, 1))
show_try("C[1, 1]", () -> C[1, 1])
show_try("isassigned(Array{Bool}(C), 1, 1)", () -> isassigned(Array{Bool}(C), 1, 1))
show_try("isassigned(C, 1, 3)", () -> isassigned(C, 1, 3))
show_try("isassigned(C, 1, 5)", () -> isassigned(C, 1, 5))

if !checkbounds(Bool, B, 1, i) && isassigned(B, 1, i) &&
   !checkbounds(Bool, C, 1, 1) && isassigned(C, 1, 1) &&
   !isassigned(Matrix{Bool}(B), 1, i) &&
   !isassigned(Array{Bool}(C), 1, 1)
    println("REPRODUCED multidimensional-bitarray-isassigned-bounds")
end
