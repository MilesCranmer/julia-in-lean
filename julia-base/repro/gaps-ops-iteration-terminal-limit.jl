# Constant-time check: construct a lazy range and perform two explicit steps.
# No collection, traversal, or allocation proportional to typemax(Int) occurs.
id = "gaps-ops-iteration-terminal-limit"
try
    if Sys.WORD_SIZE != 64
        println("This source-model witness uses 64-bit Int.")
        println("NOT_REPRODUCED $id")
    else
        r = range(0.0; step=0.0, length=typemax(Int))
        final_element = iterate(r, typemax(Int)-1)
        after_final = final_element === nothing ? nothing : iterate(r, final_element[2])
        matches = length(r) == typemax(Int) &&
                  isequal(final_element, (0.0, typemax(Int))) &&
                  isequal(after_final, (0.0, typemin(Int)))
        println("Julia ", VERSION, ": length=", length(r), ", final element/state=", final_element,
                ", next result=", after_final, ", expected=nothing")
        println(matches ? "REPRODUCED $id" : "NOT_REPRODUCED $id")
    end
catch e
    println("Unexpected error: ", typeof(e), ": ", sprint(showerror, e))
    println("NOT_REPRODUCED $id")
end
