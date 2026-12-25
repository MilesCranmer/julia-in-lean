# InexactError(name::Symbol, T, val) with a valid Union type T (or Union{})
# crashes Base.showerror with MethodError on nameof(T).
ex_union = InexactError(:convert, Union{Int, Float32}, 1.5)
err_union = try
    sprint(showerror, ex_union)
catch e
    e
end
println("showerror(InexactError(:convert, Union{Int, Float32}, 1.5)) => ", typeof(err_union), ": ", err_union)

ex_bottom = InexactError(:convert, Union{}, 1)
err_bottom = try
    sprint(showerror, ex_bottom)
catch e
    e
end
println("showerror(InexactError(:convert, Union{}, 1)) => ", typeof(err_bottom), ": ", err_bottom)

ex_nontype = InexactError(:sqrt, -1.0)
err_nontype = try
    sprint(showerror, ex_nontype)
catch e
    e
end
println("showerror(InexactError(:sqrt, -1.0)) => ", typeof(err_nontype), ": ", err_nontype)

# 1-arg InexactError duplicates the sole argument; 0-arg throws ArgumentError
s_onearg = sprint(showerror, InexactError(:convert, Int))
println("showerror(InexactError(:convert, Int)) => ", repr(s_onearg))

err_zeroarg = try
    sprint(showerror, InexactError(:convert))
catch e
    e
end
println("showerror(InexactError(:convert)) => ", typeof(err_zeroarg), ": ", err_zeroarg)

if err_union isa MethodError && err_union.f === nameof &&
   err_bottom isa MethodError && err_bottom.f === nameof &&
   err_nontype isa MethodError && err_nontype.f === nameof &&
   s_onearg == "InexactError: convert(Int64, Int64)" &&
   err_zeroarg isa ArgumentError
    println("REPRODUCED errorshow-inexacterror-union-nameof")
end
