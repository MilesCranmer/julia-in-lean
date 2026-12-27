# The value of a static parameter depends on which call came first. The first call leaves `T`
# undetermined, and its cache entry `f(::Type)` then serves calls that determine `T`.
f(x::Union{Type{T}, Type{Type{Type{Int}}}}) where {T<:Number} = @isdefined(T) ? T : :undef
g(x::Union{Type{T}, Type{Type{Type{Int}}}}) where {T<:Number} = @isdefined(T) ? T : :undef
call(f, x) = Base.inferencebarrier(f)(x)
fresh = call(f, Int)
println("f(Int) first:                   ", fresh)
println("g(Type{Type{Int}}):             ", call(g, Type{Type{Int}}))
after = call(g, Int)
println("g(Int) after it:                ", after)
fresh === Int && after === :undef && println("REPRODUCED gf-cache-shares-undetermined-sparam")
