M = [true false; false true]
vec_res = prepend!(Bool[false], M)
println("Vector{Bool} prepend!(Bool[false], M) = ", vec_res)

# Run inside a Task so StackOverflowError is caught reliably even when OS ulimit -s is unlimited.
t = Task(() -> prepend!(BitVector([false]), M))
schedule(t)
err = try
    fetch(t)
    nothing
catch e
    e isa TaskFailedException ? e.task.exception : e
end

println("BitVector    prepend!(BitVector([false]), M) = ", typeof(err))

if vec_res == Bool[true, false, false, true, false] && err isa StackOverflowError
    println("REPRODUCED bitarray-prepend-multidim-stackoverflow")
end
