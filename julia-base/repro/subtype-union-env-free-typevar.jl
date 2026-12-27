# The static parameter `T` is `Type{T'}` with a free variable `T'`, for ordinary closed types.
# Matching `Type` against `Union{T,Nothing}` gives that value, and compiled code uses it.
g(x::Union{T,Nothing}) where {T} = T
h(x::T) where {T} = T
v(x::Union{T,Nothing}) where {T} = Vector{T}()
x = Type{Type{Int}}
attempt(f) = try string(f()) catch e; string(nameof(typeof(e))) end
T = Base.inferencebarrier(g)(x)
free = Base.has_free_typevars(T)
println("typeof(x):           ", typeof(x))
println("x::T:                ", Base.inferencebarrier(h)(x))
println("x::Union{T,Nothing}: ", T, free ? " with a free variable" : "")
println("x isa T:             ", x isa T)
println("Vector{T}():         ", attempt(() -> Base.inferencebarrier(v)(x)))
free && !(x isa T) && println("REPRODUCED subtype-union-env-free-typevar")
