partial_predicate(x) = x ? true : throw(DomainError(x))

function result(f)
    try
        return f()
    catch err
        return nameof(typeof(err))
    end
end

bits = trues(3)
values = Array(bits)
vector_results = (
    findfirst(partial_predicate, values),
    findlast(partial_predicate, values),
    findnext(partial_predicate, values, 2),
    findprev(partial_predicate, values, 2),
)
bit_results = (
    result(() -> findfirst(partial_predicate, bits)),
    result(() -> findlast(partial_predicate, bits)),
    result(() -> findnext(partial_predicate, bits, 2)),
    result(() -> findprev(partial_predicate, bits, 2)),
)
println("Vector{Bool} results = ", vector_results)
println("BitVector results = ", bit_results)

vector_calls = Bool[]
bit_calls = Bool[]
findfirst(x -> (push!(vector_calls, x); x), values)
findfirst(x -> (push!(bit_calls, x); x), bits)
println("Vector{Bool} predicate calls = ", vector_calls)
println("BitVector predicate calls = ", bit_calls)

if vector_results == (1, 3, 2, 2) &&
   bit_results == (:DomainError, :DomainError, :DomainError, :DomainError) &&
   vector_calls == [true] && bit_calls == [false, true]
    println("REPRODUCED bitarray-find-predicate-absent-value")
end
