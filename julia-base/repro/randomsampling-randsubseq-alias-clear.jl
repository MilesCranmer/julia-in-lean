using Random

A = collect(1:8)
err = try
    randsubseq!(Xoshiro(1), A, A, 0.5)
    nothing
catch e
    e
end
println("result array after randsubseq!(rng, A, A, 0.5) = ", A)
println("exception = ", err)
if err isa BoundsError && isempty(A)
    println("REPRODUCED randomsampling-randsubseq-alias-clear")
else
    error("unexpected aliasing behavior: $err, A=$A")
end
