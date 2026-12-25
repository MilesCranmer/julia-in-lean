A = [1 2; 3 4]
push_actual = mapslices(x -> (push!(x, 100); sum(x)), A; dims=1)
push_expected = [104 106]

pop_actual = mapslices(pop!, A; dims=1)
pop_expected = [3 4]

str_actual = mapslices(pop!, ["a" "b"; "c" "d"]; dims=1)
str_expected = ["c" "d"]

pop3_err = try
    mapslices(pop!, [1 2 3; 4 5 6]; dims=1)
    nothing
catch e
    e
end

println("push! numeric: actual = ", push_actual, ", expected = ", push_expected)
println("pop!  numeric: actual = ", pop_actual, ", expected = ", pop_expected)
println("pop!  string : actual = ", str_actual, ", expected = ", str_expected)
println("pop!  3-col  : ", pop3_err === nothing ? "ok" : sprint(showerror, pop3_err))

if push_actual != push_expected && pop_actual != pop_expected &&
   str_actual == str_expected && pop3_err isa ArgumentError
    println("REPRODUCED abstractarray-mapslices-reuse-resized-slice")
end
