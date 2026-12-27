# `<:`, `typeintersect` and a method definition throw for valid types. The only value of `N` is
# the symbol `:a`, which is not valid in the bound `NTuple{N}` of another variable.
const A = Ref{Tuple{Val{N}, NTuple{N}} where N}
const B = Ref{Union{Tuple{Val{:a}, T}, Tuple{Val{N}, NTuple{N}} where N}} where T
attempt(f) = try
    string(f())
catch e
    e isa TypeError || rethrow()
    "TypeError: got $(repr(e.got))"
end
subtype(@nospecialize(a), @nospecialize(b)) = a <: b
f(::B) = 1
results = [attempt(() -> subtype(A, B)), attempt(() -> (@eval f(::A) = 2; "method defined"))]
foreach(println, results)
all(startswith("TypeError"), results) && println("REPRODUCED subtype-value-parameter-bound-throws")
