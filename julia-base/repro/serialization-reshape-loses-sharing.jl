using Serialization

function roundtrip(x)
    io = IOBuffer()
    serialize(io, x)
    seekstart(io)
    deserialize(io)
end

source = collect(1:6)
matrix = reshape(source, 2, 3)
restored_source, restored_matrix = roundtrip((source, matrix))

restored_source[1] = 99
restored_matrix[2] = 88

control_a, control_b = roundtrip((source, source))
control_a[1] = 77

println("restored source = ", restored_source)
println("restored matrix = ", restored_matrix)
println("shared-object control = ", control_b, "; identical = ", control_a === control_b)

if restored_matrix[1] == 1 && restored_source[2] == 2 && control_b[1] == 77
    println("REPRODUCED serialization-reshape-loses-sharing")
end
