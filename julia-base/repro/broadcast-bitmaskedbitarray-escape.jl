a = falses(4)
b = falses(4)
m = BitVector([true, false, true, false])

r_bit = (b[m] .= true)
println("typeof(b[m] .= true) = ", typeof(r_bit))

a_vec = fill(false, 4)
b_vec = fill(false, 4)
r_vec = (a_vec[m] .= b_vec[m] .= true)
println("Vector{Bool} chained a_vec[m] .= b_vec[m] .= true => a_vec=", a_vec, " b_vec=", b_vec, " typeof(ret)=", typeof(r_vec))

chained_err = nothing
try
    a[m] .= b[m] .= true
catch e
    global chained_err = e
end
println("BitVector chained a[m] .= b[m] .= true => ", chained_err === nothing ? "OK" : string(typeof(chained_err), ": ", first(split(sprint(showerror, chained_err), '\n'))))

sum_err = nothing
try
    sum(b[m] .= true)
catch e
    global sum_err = e
end
println("sum(b[m] .= true) => ", sum_err === nothing ? "OK" : string(typeof(sum_err), ": ", first(split(sprint(showerror, sum_err), '\n'))))

ok = !(r_bit isa AbstractArray) &&
     r_bit isa Base.Broadcast.BitMaskedBitArray &&
     r_vec isa AbstractArray &&
     a_vec == Bool[true, false, true, false] &&
     chained_err isa MethodError &&
     sum_err isa MethodError

println(ok ? "REPRODUCED broadcast-bitmaskedbitarray-escape" : "NOT_REPRODUCED broadcast-bitmaskedbitarray-escape")
