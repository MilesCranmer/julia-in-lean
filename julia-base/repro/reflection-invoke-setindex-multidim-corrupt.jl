# 1. Multi-dimensional setindex! silently drops indices after the first
A = zeros(Int, 2, 2)
@invokelatest A[1, 2] = 99
println("After `@invokelatest A[1, 2] = 99`: A = ", repr(A))
println("A[1, 1] = ", A[1, 1], " (expected 0), A[1, 2] = ", A[1, 2], " (expected 99)")

B = zeros(Int, 2, 2)
@invoke (B::Matrix{Int})[1::Int, 2::Int] = 77::Int
println("After `@invoke (B::Matrix{Int})[1::Int, 2::Int] = 77::Int`: B = ", repr(B))
println("B[1, 1] = ", B[1, 1], " (expected 0), B[1, 2] = ", B[1, 2], " (expected 77)")

# 2. 0-index setindex! crashes macro expansion with BoundsError
r = Ref(0)
e0 = try
    macroexpand(Main, :(@invokelatest r[] = 42))
    nothing
catch e
    e
end
println("macroexpand(:(@invokelatest r[] = 42)) => ", typeof(e0), ": ", sprint(showerror, e0))

e1 = try
    macroexpand(Main, :(@invoke (r::Ref{Int})[] = 42::Int))
    nothing
catch e
    e
end
println("macroexpand(:(@invoke (r::Ref{Int})[] = 42::Int)) => ", typeof(e1), ": ", sprint(showerror, e1))

# 3. Literal tuple RHS/index is flattened into separate arguments
mutable struct Box; f; end
b = Box(nothing)
e2 = try
    @invokelatest b.f = (1, 2)
    nothing
catch e
    e
end
println("@invokelatest b.f = (1, 2) => ", typeof(e2), ": ", first(split(sprint(showerror, e2), '\n')))

M = Matrix{Any}(undef, 2, 2)
fill!(M, 0)
@invokelatest M[1] = (99, 2)
println("After `@invokelatest M[1] = (99, 2)`: M[1] = ", repr(M[1]), ", M[2, 1] = ", repr(M[2, 1]))

d = Dict((1,) => :ok)
e3 = try
    @invokelatest d[(1,)]
    nothing
catch e
    e
end
println("@invokelatest Dict((1,) => :ok)[(1,)] => ", typeof(e3), ": ", first(split(sprint(showerror, e3), '\n')))

if A[1, 1] == 99 && A[1, 2] == 0 &&
   B[1, 1] == 77 && B[1, 2] == 0 &&
   e0 isa BoundsError && e1 isa BoundsError &&
   e2 isa MethodError && M[1] == 0 && M[2, 1] == 99 && e3 isa KeyError
    println("REPRODUCED reflection-invoke-setindex-multidim-corrupt")
end
