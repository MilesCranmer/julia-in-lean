struct HugeValidPredicateString <: AbstractString end
Base.ncodeunits(::HugeValidPredicateString) = typemax(Int)
Base.firstindex(::HugeValidPredicateString) = 1
Base.lastindex(::HugeValidPredicateString) = typemax(Int)
Base.isvalid(::HugeValidPredicateString, i::Int) = 1 <= i <= typemax(Int)
Base.getindex(::HugeValidPredicateString, i::Int) = 'x'
Base.nextind(::HugeValidPredicateString, i::Int) = i + 1
Base.iterate(::HugeValidPredicateString, i::Int=1) = i <= typemax(Int) ? ('x', i + 1) : nothing

const id = "strings-search-predicate-reverse"
try
    result = findprev(_ -> true, HugeValidPredicateString(), 1)
    if result == 1
        println("Correct result: ", result)
    else
        println("Unexpected result: ", result)
    end
catch err
    if err isa BoundsError
        println("Observed BoundsError for valid start 1 and an accepting predicate")
        println("REPRODUCED ", id)
    else
        println("Unexpected exception: ", typeof(err))
    end
end
