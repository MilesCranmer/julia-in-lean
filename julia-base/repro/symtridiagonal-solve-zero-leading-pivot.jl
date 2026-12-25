using LinearAlgebra

A = SymTridiagonal([0.0, 0.0], [1.0])
b = [1.0, 2.0]
structured = try
    A \ b
catch e
    e
end
dense = Matrix(A) \ b
println("SymTridiagonal solve: ", structured)
println("dense solve: ", dense)
if structured isa LinearAlgebra.ZeroPivotException && dense == [2.0, 1.0]
    println("REPRODUCED symtridiagonal-solve-zero-leading-pivot")
else
    error("unexpected solve results")
end
