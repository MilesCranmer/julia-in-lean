using REPL

parent = "xxhello\\;worldyy"
query = SubString(parent, 3, prevind(parent, lastindex(parent), 2))
control = REPL.History.ConditionSet(String(query))
println("query = ", repr(query), " :: ", typeof(query))
println("String control words = ", control.words)

try
    parsed = REPL.History.ConditionSet(query)
    println("SubString words = ", parsed.words)
catch err
    println("SubString error = ", sprint(showerror, err))
    err isa TypeError && println("REPRODUCED repl-conditionset-substring-escaped-separator")
end
