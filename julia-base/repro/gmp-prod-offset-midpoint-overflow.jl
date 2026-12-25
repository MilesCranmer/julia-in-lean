struct HighAxisBigs <: AbstractVector{BigInt} end
const HI = typemax(Int) - 1
const LO = HI - 16
Base.size(::HighAxisBigs) = (17,)
Base.axes(::HighAxisBigs) = (Base.IdentityUnitRange(LO:HI),)
Base.IndexStyle(::Type{HighAxisBigs}) = IndexLinear()
Base.iterate(::HighAxisBigs, i::Int=1) = i <= 17 ? (big(2), i + 1) : nothing
Base.getindex(a::HighAxisBigs, i::Int) = LO <= i <= HI ? big(2) : throw(BoundsError(a, i))

result = try
    prod(HighAxisBigs())
catch err
    err
end
println("result: ", repr(result))
result == big(2)^17 || println("REPRODUCED gmp-prod-offset-midpoint-overflow")
