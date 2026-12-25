using InteractiveUtils

# Two overloads with swapped (Function, Int) vs (Int, Function) positional args
f_swap(g::Function, x::Int; k::Int=0) = (:correct_fn_first, g(x) + k)
f_swap(x::Int, g::Function; k::Int=0) = (:wrong_int_first, g(x) + k)

# Single overload taking (Function, Int) only
f_only(g::Function, x::Int; k::Int=0) = g(x) + k

actual_res = f_swap(10, k=1) do y
    y * 2
end
m_comma = @which f_swap(10, k=1) do y
    y * 2
end
m_semi = @which f_swap(10; k=1) do y
    y * 2
end
ct_comma = @code_typed f_swap(10, k=1) do y
    y * 2
end
ct_semi = @code_typed f_swap(10; k=1) do y
    y * 2
end

m_only_err = try
    @which f_only(10, k=1) do y
        y * 2
    end
catch e
    e
end

m_both_semi_and_comma = @which f_swap(10, k=1; ) do y
    y * 2
end

println("f_swap(10, k=1) do ... actual result   = ", actual_res)
println("@which f_swap(10, k=1) do ...          = ", m_comma)
println("@which f_swap(10; k=1) do ...          = ", m_semi)
println("@which f_swap(10, k=1; ) do ...        = ", m_both_semi_and_comma)
println("@code_typed f_swap(10, k=1) return ty  = ", ct_comma.second)
println("@code_typed f_swap(10; k=1) return ty  = ", ct_semi.second)
println("@which f_only(10, k=1) do ...          = ", typeof(m_only_err), ": ", m_only_err)

if actual_res == (:correct_fn_first, 21) &&
   m_comma !== m_semi &&
   m_both_semi_and_comma !== m_semi &&
   m_only_err isa ErrorException
    println("REPRODUCED interactiveutils-do-kwarg-order")
end
