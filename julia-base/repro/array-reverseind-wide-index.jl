struct HugeReverseVector <: AbstractVector{Int}
end
Base.size(::HugeReverseVector) = (typemax(Int),)
Base.getindex(::HugeReverseVector, i::Int) = i

v = HugeReverseVector()
i = Int128(1)
expected = Int128(typemax(Int))
actual = reverseind(v, i)
println("reverseind result=", actual, " expected=", expected)
@assert actual != expected
println("REPRODUCED array-reverseind-wide-index")

struct SmallOffsetReverse <: AbstractVector{Int} end
Base.size(::SmallOffsetReverse) = (4,)
Base.axes(::SmallOffsetReverse) = (Base.IdentityUnitRange(-2:1),)
Base.IndexStyle(::Type{SmallOffsetReverse}) = IndexLinear()
Base.getindex(::SmallOffsetReverse, i::Int) =
    -2 <= i <= 1 ? i : throw(BoundsError())

small = SmallOffsetReverse()
li = LinearIndices(small)
unsigned_index = UInt(1)
unsigned_result = reverseind(small, unsigned_index)
unsigned_error = try
    small[unsigned_result]
    nothing
catch e
    e
end

println("first(li), last(li) = ", (first(li), last(li)))
println("checkindex(Bool, axes(small, 1), UInt(1)) = ",
        checkindex(Bool, axes(small, 1), unsigned_index))
println("small[UInt(1)] = ", small[unsigned_index])
println("reverseind(small, UInt(1)) = ", repr(unsigned_result), " expected=-2")
println("small[reverseind(small, UInt(1))] = ",
        unsigned_error === nothing ? "no error" : sprint(showerror, unsigned_error))
println("control reverseind(small, 1) = ", reverseind(small, 1))
println("control reverseind([10, 20, 30], UInt(1)) = ",
        repr(reverseind([10, 20, 30], unsigned_index)))

checkindex(Bool, axes(small, 1), unsigned_index) &&
    small[unsigned_index] == 1 &&
    unsigned_result != -2 &&
    unsigned_error isa InexactError &&
    reverseind(small, 1) == -2 &&
    reverseind([10, 20, 30], unsigned_index) == 3 &&
    println("REPRODUCED array-reverseind-unsigned-offset-index")
