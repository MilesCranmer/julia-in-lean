function show_res(label, f)
    try
        r = f()
        println(label, " = ", repr(r))
        return (:ok, r)
    catch e
        println(label, " = ", typeof(e), ": ", first(split(sprint(showerror, e), "\n")))
        return (:err, e)
    end
end

v_narrow = [1, 2, 1, 2, 1, 2]
v_wide   = [1, 2, 3]

st1, r1 = show_res("sortperm([1,2,1,2,1,2]; dims=99)", () -> sortperm(v_narrow; dims=99))
st2, r2 = show_res("sortperm([1,2,1,2,1,2]; totally_bogus=42)", () -> sortperm(v_narrow; totally_bogus=42))
st3, _  = show_res("sortperm([1,2,3]; dims=99)", () -> sortperm(v_wide; dims=99))
st4, _  = show_res("sortperm([1,2,3]; totally_bogus=42)", () -> sortperm(v_wide; totally_bogus=42))

@assert st1 == :ok && r1 == [1, 3, 5, 2, 4, 6]
@assert st2 == :ok && r2 == [1, 3, 5, 2, 4, 6]
@assert st3 == :err
@assert st4 == :err
println("REPRODUCED sort-sortperm-int-range-ignores-invalid-kwargs")
