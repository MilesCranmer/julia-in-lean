# base/set.jl:931-940 removes and inserts each IdDict replacement in one loop.
# Swapping both identity keys must preserve two distinct keys and both values.
println("JULIA ", VERSION, " COMMIT ", Base.GIT_VERSION_INFO.commit)
source = IdDict(1 => :one, 2 => :two)
swapkey(pair) = (3 - first(pair)) => last(pair)
result = replace(swapkey, source)
reference = IdDict(2 => :one, 1 => :two)
inplace = replace!(swapkey, copy(source))
println("source = ", repr(sort!(collect(source); by=first)))
println("replace result = ", repr(sort!(collect(result); by=first)))
println("replace! result = ", repr(sort!(collect(inplace); by=first)))
println("expected = ", repr(sort!(collect(reference); by=first)))
@assert length(source) == 2 && source[1] === :one && source[2] === :two
@assert isequal(inplace, reference)
if length(result) == 1 && !isequal(result, reference)
    println("REPRODUCED set-replace-iddict-key-swap")
else
    println("NOT_REPRODUCED set-replace-iddict-key-swap")
end
