mutable struct LastDigitVector <: AbstractVector{Int}
    value::Int
end

Base.size(::LastDigitVector) = (1,)
Base.axes(::LastDigitVector) = (typemax(Int):typemax(Int),)
Base.IndexStyle(::Type{LastDigitVector}) = IndexLinear()
Base.getindex(a::LastDigitVector, i::Int) =
    i == typemax(Int) ? a.value : throw(BoundsError(a, i))
Base.setindex!(a::LastDigitVector, value, i::Int) =
    i == typemax(Int) ? (a.value = Int(value)) : throw(BoundsError(a, i))

function attempt(base)
    a = LastDigitVector(0)
    result = try
        digits!(a, 1; base)
        "returned"
    catch err
        err isa BoundsError ? "BoundsError at index $(err.i)" : string(typeof(err))
    end
    println("digits!(a, 1; base=$base): ", result, "; stored value = ", a.value)
    return result, a.value
end

negative = attempt(-2)
positive = attempt(2)
allocated = digits(1; base=-2)
println("digits(1; base=-2) = ", allocated)

if negative == ("BoundsError at index $(typemin(Int))", 1) &&
        positive == ("returned", 1) && allocated == [1]
    println("REPRODUCED intfuncs-digits-negative-base-typemax-axis")
end
