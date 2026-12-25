struct HugePredicateErrorString <: AbstractString end
Base.ncodeunits(::HugePredicateErrorString) = typemax(Int)
Base.firstindex(::HugePredicateErrorString) = 1
Base.lastindex(::HugePredicateErrorString) = typemax(Int)
Base.isvalid(::HugePredicateErrorString, i::Int) = i == 1

function throws_bounds_before_predicate(search)
    try
        search(_ -> error("predicate sentinel"), HugePredicateErrorString(), 1)
    catch err
        return err isa BoundsError
    end
    return false
end

if throws_bounds_before_predicate(findnext) && throws_bounds_before_predicate(findprev)
    println("Both directions throw BoundsError before invoking the predicate")
    println("REPRODUCED strings-search-predicate-error-propagation")
else
    println("Unexpected predicate-search result")
end
