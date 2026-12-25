B = falses(65)
B[1] = true
I = falses(65)
I[1] = true
I[65] = true

A = Vector(B)
A[I] = view(A, [65, 1])
B[I] = view(B, [65, 1])

Brev = falses(65)
Brev[1] = true
Arev = Vector(Brev)
Arev[trues(65)] = view(Arev, 65:-1:1)
Brev[trues(65)] = view(Brev, 65:-1:1)

println("swap    Vector{Bool}: count=", count(A), " A[1]=", A[1], " A[65]=", A[65])
println("swap    BitVector   : count=", count(B), " B[1]=", B[1], " B[65]=", B[65])
println("reverse Vector{Bool}: count=", count(Arev), " Arev[1]=", Arev[1], " Arev[65]=", Arev[65])
println("reverse BitVector   : count=", count(Brev), " Brev[1]=", Brev[1], " Brev[65]=", Brev[65])

if A[65] && !A[1] && count(A) == 1 &&
   count(B) == 0 && !B[65] &&
   Arev[65] && !Arev[1] && count(Arev) == 1 &&
   count(Brev) == 0 && !Brev[65]
    println("REPRODUCED bitarray-setindex-mask-alias")
end
