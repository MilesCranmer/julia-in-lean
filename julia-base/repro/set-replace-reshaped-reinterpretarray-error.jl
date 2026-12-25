A = reinterpret(reshape, Int32, Int64[1, 2])
expected_pair = replace(collect(A), Int32(1) => Int32(9))
expected_fn = replace(x -> x + Int32(1), collect(A))

err_pair = try
    replace(A, Int32(1) => Int32(9))
    nothing
catch e
    e
end

err_fn = try
    replace(x -> x + Int32(1), A)
    nothing
catch e
    e
end

println("collect replace pair: ", expected_pair)
println("replace(A, 1=>9)    : ", err_pair === nothing ? "ok" : sprint(showerror, err_pair))
println("replace(f, A)       : ", err_fn === nothing ? "ok" : sprint(showerror, err_fn))

if err_pair isa ErrorException && err_fn isa ErrorException &&
   occursin("SCartesianIndex2", err_pair.msg) && occursin("SCartesianIndex2", err_fn.msg)
    println("REPRODUCED set-replace-reshaped-reinterpretarray-error")
end
