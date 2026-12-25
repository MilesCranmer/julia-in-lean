id = "iddicts-idset-eltype"

# push! accepts a value outside IdSet's declared element type.
bad_iter = IdSet{Int}()
push!(bad_iter, "a string")
accepted = ("a string" in bad_iter) && length(bad_iter) == 1
iter_error = try
    collect(bad_iter)
    "no error"
catch e
    typeof(e)
end
set_error = try
    push!(Set{Int}(), "a string")
    "accepted"
catch e
    typeof(e)
end

# union! trusts the declared Bool eltype and stops at max_values(Bool), even
# though s already contains an Int that is distinct under IdSet identity.
s = push!(Base.IdSet{Bool}(), 1)
t = push!(push!(Base.IdSet{Bool}(), true), false)
ref = copy(s)
foreach(x -> push!(ref, x), t)
union!(s, t)
union_result = (length(s), true in s, false in s)
push_result = (length(ref), true in ref, false in ref)
s_collect = try
    collect(s)
    "no error"
catch e
    typeof(e)
end

control = push!(Base.IdSet{Bool}(), true)
union!(control, t)
control_result = (length(control), true in control, false in control)

# The eltype guard prevents early exit for an Any input on pinned Julia.
any_input = IdSet{Bool}(Any[1, 2, true, false])
any_result = (length(any_input), true in any_input, false in any_input)
set_control = collect(push!(Set{Bool}(), 1))

println("IdSet{Int} push!(s, \"a string\"): in = ", "a string" in bad_iter,
        ", length = ", length(bad_iter))
println("collect(IdSet{Int}) threw: ", iter_error)
println("push!(Set{Int}(), \"a string\") threw: ", set_error)
println("union! result (length, true in, false in) = ", union_result)
println("one-by-one result (length, true in, false in) = ", push_result)
println("collect(union! result) threw: ", s_collect)
println("valid Bool control (length, true in, false in) = ", control_result)
println("Any-input constructor (length, true in, false in) = ", any_result)
println("Set{Bool} conversion control = ", set_control)

reproduced =
    accepted && iter_error === TypeError && set_error === MethodError &&
    union_result == (2, true, false) &&
    push_result == (3, true, true) &&
    s_collect === TypeError &&
    control_result == (2, true, true) &&
    set_control == Bool[1]
println((reproduced ? "REPRODUCED " : "NOT_REPRODUCED ") * id)
