struct HugeCharacterWrapperString <: AbstractString end
Base.ncodeunits(::HugeCharacterWrapperString) = typemax(Int)
Base.firstindex(::HugeCharacterWrapperString) = 1
Base.lastindex(::HugeCharacterWrapperString) = typemax(Int)
Base.isvalid(::HugeCharacterWrapperString, i::Int) = i == 1

function throws_bounds(search)
    try
        search('x', HugeCharacterWrapperString(), 1)
    catch err
        return err isa BoundsError
    end
    return false
end

if throws_bounds(findnext) && throws_bounds(findprev)
    println("Both character wrappers throw BoundsError before comparing a character")
    println("REPRODUCED strings-search-abstract-character-wrappers")
else
    println("Unexpected character-wrapper result")
end
