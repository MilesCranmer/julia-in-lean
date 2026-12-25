using Test

v = [10, 20, 30]
println("v[end] = ", v[end], ", v[begin] = ", v[begin], ", v[1:end] = ", v[1:end])

e_end = try
    @eval @inferred v[end]
    nothing
catch e
    e
end
println("@inferred v[end] => ", typeof(e_end), ": ", e_end)

e_begin = try
    @eval @inferred v[begin]
    nothing
catch e
    e
end
println("@inferred v[begin] => ", typeof(e_begin), ": ", e_begin)

e_slice = try
    @eval @inferred v[1:end]
    nothing
catch e
    e
end
println("@inferred v[1:end] => ", typeof(e_slice), ": ", e_slice)

if e_end isa UndefVarError && e_end.var === :end &&
   e_begin isa UndefVarError && e_begin.var === :begin &&
   e_slice isa UndefVarError && e_slice.var === :end
    println("REPRODUCED test-inferred-ref-begin-end")
end
